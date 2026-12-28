use rustmath::{
    CertError, Chain, ChainIssue, DerivationCheck, Error, Goal, Interpretation, LinkCheck, Profile,
    Query, Reason, ReasonStatus, Session, Status, Timing, Verdict,
};
use serde_json::{Value, json};
type Result = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn a_true_equivalence_with_a_false_reason_replays_as_rejected() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let check = s.verify_step(
        Query::compare(Goal::Solutions, "x^2=0", "x=0"),
        Some(&Reason::Divide {
            divisor: "x".into(),
        }),
        b,
    )?;
    assert_eq!(check.statement().status(), Status::Certified);
    assert_eq!(check.reason(), ReasonStatus::UnmetCondition);
    let proof = check.export(b)?;
    let DerivationCheck::Step(redone) =
        s.verify_derivation_certificate(check.submission(), &proof, b)?
    else {
        return Err("wrong submission kind".into());
    };
    assert_eq!(check, redone);
    assert!(!redone.accepted());
    let true_reason = s.verify_step(
        Query::compare(Goal::Solutions, "x^2=0", "x=0"),
        Some(&Reason::SignTable {}),
        b,
    )?;
    assert!(true_reason.accepted());
    assert!(
        s.verify_derivation_certificate(true_reason.submission(), &proof, b)
            .is_err()
    );
    Ok(())
}

#[test]
fn coverage_and_endpoint_do_not_certify_one_another() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let d = s.restrict("xy=0", &["x", "y"], b)?;
    let graph: Chain = serde_json::from_value(json!({"start":"x+y=1","answer":r"x=1\lor y=1",
   "steps":[{"kind":"step","from":0,"when":"x=1","to":"y=0"}]}))?;
    let check = d.verify_chain(&graph, b)?;
    assert_eq!(check.issue(), Some(ChainIssue::MissingCase { parent: 0 }));
    assert_eq!(check.endpoint().status(), Status::Certified);
    let proof = check.export(b)?;
    let input = check.submission();
    let d2 = s.restrict_claim("xy=0", &["x", "y"], b)?;
    let DerivationCheck::Chain(replayed) = d2.verify_derivation_certificate(input, &proof, b)?
    else {
        return Err("wrong submission kind".into());
    };
    assert_eq!(check, replayed);
    assert!(
        s.restrict_claim("y=0", &["x", "y"], b)?
            .verify_derivation_certificate(input, &proof, b)
            .is_err()
    );
    assert!(
        s.restrict_claim("xy=0", &["y", "x"], b)?
            .verify_derivation_certificate(input, &proof, b)
            .is_err()
    );
    assert!(s.verify_derivation_certificate(input, &proof, b).is_err());
    Ok(())
}

fn filter() -> std::result::Result<Chain, serde_json::Error> {
    serde_json::from_value(json!({
      "start":r"\sqrt{x+2}=x", "answer":"x=2",
      "steps":[
        {"from":0,"kind":"step","to":"x+2=x^2","goal":"implies","reason":{"rule":"square"}},
        {"from":1,"kind":"filter","to":"x=2"}
      ]
    }))
}

#[test]
fn no_missing_reordered_or_unused_leaves() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let c = s.verify_chain(&filter()?, b)?;
    assert!(c.accepted());
    let input = c.submission();
    let proof = c.export(b)?;
    let DerivationCheck::Chain(again) = s.verify_derivation_certificate(input, &proof, b)? else {
        return Err("wanted a chain".into());
    };
    assert_eq!(c, again);
    let source: Value = serde_json::from_str(&proof)?;
    let n = source["leaves"].as_array().ok_or("expected leaves")?.len();
    assert!(n >= 5);
    for i in 0..n {
        let mut changed = source.clone();
        changed["leaves"]
            .as_array_mut()
            .ok_or("missing leaves")?
            .remove(i);
        assert!(
            s.verify_derivation_certificate(input, &changed.to_string(), &mut s.budget())
                .is_err()
        );
    }
    for i in 1..n {
        let mut changed = source.clone();
        changed["leaves"]
            .as_array_mut()
            .ok_or("expected leaves")?
            .swap(i - 1, i);
        if changed != source {
            assert!(
                s.verify_derivation_certificate(input, &changed.to_string(), &mut s.budget())
                    .is_err()
            );
        }
    }
    let mut extra = source.clone();
    extra["leaves"]
        .as_array_mut()
        .ok_or("expected array")?
        .push(source["leaves"][0].clone());
    let mut version = source.clone();
    version["version"] = json!(99);
    let mut cause = source.clone();
    cause["submission"]["steps"][0]["reason"] = json!({"rule":"sign_table"});
    let mut bad = source.clone();
    bad["accepted"] = json!(true);
    for changed in [extra, version, cause, bad] {
        assert!(
            s.verify_derivation_certificate(input, &changed.to_string(), &mut s.budget())
                .is_err()
        );
    }
    let duplicate = format!(r#"{{"version":1,{}"#, &proof[1..]);
    assert!(matches!(
        s.verify_derivation_certificate(input, &duplicate, b),
        Err(Error::Evidence(CertError::DuplicateKey))
    ));
    Ok(())
}

#[test]
fn rejected_ancestors_block_children_even_with_the_right_answer() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let graph = serde_json::from_value(json!({
    "start":"x^2=x", "answer":r"x=0\lor x=1",
    "steps":[{"kind":"step","from":0,"to":"x=1"},
             {"kind":"step","from":1,"to":"1=x","reason":{"rule":"swap"}}]
    }))?;
    let c = s.verify_chain(&graph, b)?;
    assert!(matches!(c.links()[1], LinkCheck::Blocked { ancestor: 1 }));
    assert_eq!(c.endpoint().status(), Status::Certified);
    let proof = c.export(b)?;
    let DerivationCheck::Chain(v) = s.verify_derivation_certificate(c.submission(), &proof, b)?
    else {
        return Err("wanted a chain".into());
    };
    assert_eq!(v, c);
    let mut edit = serde_json::to_value(c.submission())?;
    edit["steps"][1]["from"] = json!(0);
    assert!(
        s.verify_derivation_certificate(&serde_json::from_value(edit)?, &proof, b)
            .is_err()
    );
    Ok(())
}

#[test]
fn replay_uses_the_expanded_rules_without_running_definitions() -> Result {
    let base = Session::new(Interpretation::Programmable, Profile::Interactive);
    let b = &mut base.budget();
    let s = base
        .define("f(t)", "t+1", Timing::Captured, b)?
        .define("a", "2", Timing::Captured, b)?
        .assuming("f(x)>0", b)?;
    let graph = serde_json::from_value(json!({
    "start":"f(x)=a","steps":[{"kind":"step","from":0,"to":"x+1+a=4",
                        "reason":{"rule":"add","term":"a"}}],"answer":"x=1"
    }))?;
    let c = s.verify_chain(&graph, b)?;
    assert!(c.accepted());
    let input = c.submission();
    let proof = c.export(b)?;
    let raw = serde_json::to_value(input)?;
    assert_eq!(raw["steps"][0]["reason"]["term"], "2");
    assert!(!raw["start"].as_str().ok_or("no start")?.contains('f'));
    let other =
        base.define("f(t)", "f(t)", Timing::Delayed, b)?
            .define("x", "7", Timing::Captured, b)?;
    let same = other.assuming_claim("x+1>0", b)?;
    let DerivationCheck::Chain(out) = same.verify_derivation_certificate(input, &proof, b)? else {
        return Err("wanted a chain".into());
    };
    assert_eq!(out, c);
    assert!(
        other
            .verify_derivation_certificate(input, &proof, b)
            .is_err()
    );
    Ok(())
}

#[test]
fn an_exclusion_has_a_parent_obligation_and_an_original_scope() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let graph = serde_json::from_value(json!({
    "start":"x^2=2","answer":"x^2=2",
    "steps":[
       {"kind":"step","from":0,"when":r"x\ne0","to":"x^2=2","reason":{"rule":"identity"}},
       {"kind":"exclude","from":0,"when":"x=0"},
       {"kind":"step","from":1,"when":"x>0","to":"2=x^2","reason":{"rule":"swap"}},
       {"kind":"step","from":1,"when":"x<0","to":"x^2=2"}
    ]}))?;
    let c = s.verify_chain(&graph, b)?;
    assert_eq!(c.cases().len(), 2);
    assert!(c.accepted());
    let input = c.submission();
    let proof = c.export(b)?;
    let DerivationCheck::Chain(copy) = s.verify_derivation_certificate(input, &proof, b)? else {
        return Err("wanted a chain".into());
    };
    assert_eq!(copy, c);
    for (i, key, v) in [
        (1, "when", json!("x<0")),
        (3, "from", json!(0)),
        (2, "when", json!("x>1")),
    ] {
        let mut swapped: Value = serde_json::from_str(&proof)?;
        swapped["submission"]["steps"][i][key] = v;
        let new_graph = serde_json::from_value(swapped["submission"].clone())?;
        assert!(
            s.verify_derivation_certificate(&new_graph, &swapped.to_string(), &mut s.budget())
                .is_err()
        );
    }
    Ok(())
}

#[test]
fn the_original_and_the_correction_are_different_derivations() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let d = s.restrict("xy=0", &["x", "y"], b)?;
    let graph = serde_json::from_value(json!({"start":"x+y=1","answer":r"x=1\lor y=1",
   "steps":[{"kind":"step","from":0,"when":"x=1","to":"y=0"}]}))?;
    let r = d.review_chain(&graph, rustmath::ReviewMode::Repair, b)?;
    let c = &r.original;
    let fixed = &r.repair.ok_or("no correction")?.check;
    for (claim, expected, other) in [(c, false, fixed), (fixed, true, c)] {
        let proof = claim.export(b)?;
        let checked =
            d.verify_derivation_certificate(claim.submission(), &proof, &mut s.budget())?;
        assert_eq!(checked.accepted(), expected);
        assert!(
            d.verify_derivation_certificate(other.submission(), &proof, &mut s.budget())
                .is_err()
        );
    }
    Ok(())
}

#[test]
fn common_domain_vacuity_stays_unknown() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let d = s.restrict("xy=0", &["x", "y"], b)?;
    let c = d.verify_step(
        Query::compare(Goal::Common, "1/x", "1/y"),
        Some(&Reason::SignTable {}),
        b,
    )?;
    assert_eq!(c.statement().status(), Status::Unknown);
    let proof = c.export(b)?;
    let DerivationCheck::Step(copy) = d.verify_derivation_certificate(c.submission(), &proof, b)?
    else {
        return Err("wanted a step".into());
    };
    assert_eq!(copy, c);
    assert!(!copy.accepted());
    Ok(())
}

#[test]
fn replay_rejects_noncanonical_nested_fields_and_exhaustion() -> Result {
    let s = Session::default();
    let mut b = s.budget();
    let c = s.verify_chain(&filter()?, &mut b)?;
    let data = c.export(&mut b)?;
    let input = c.submission();
    let mut packet: Value = serde_json::from_str(&data)?;
    packet["leaves"][0]["request"]["unread"] = json!(true);
    assert!(matches!(
        s.verify_derivation_certificate(input, &packet.to_string(), &mut s.budget()),
        Err(Error::Evidence(_))
    ));
    let limits = rustmath::Limits {
        operations: 1,
        ..rustmath::Limits::INTERACTIVE
    };
    let result = s.verify_derivation_certificate(input, &data, &mut rustmath::Budget::new(limits));
    assert!(matches!(result, Err(Error::Resource(_) | Error::Graph(_))));
    let cancelled = rustmath::Cancellation::default();
    cancelled.cancel();
    let mut b = rustmath::Budget::with_cancellation(rustmath::Limits::INTERACTIVE, cancelled);
    assert!(matches!(
        s.verify_derivation_certificate(input, &data, &mut b),
        Err(Error::Resource(_))
    ));
    assert!(
        s.verify_derivation_certificate(input, &data, &mut s.budget())?
            .accepted()
    );
    Ok(())
}

#[test]
fn the_rule_argument_is_in_the_same_ambient_space() -> Result {
    let s = Session::default();
    let b = &mut s.budget();
    let add = Reason::Add { term: "y-y".into() };
    let q = Query::compare(Goal::Solutions, "1=1", "1=1");
    let c = s.verify_step(q, Some(&add), b)?;
    assert!(c.accepted());
    assert_eq!(c.statement().statement().variable, "y");
    let proof = c.export(b)?;
    assert!(
        s.for_variable("y", b)?
            .verify_derivation_certificate(c.submission(), &proof, b)?
            .accepted()
    );
    assert!(
        s.verify_step(Query::compare(Goal::Solutions, "x=0", "x=0"), Some(&add), b)
            .is_err()
    );
    let d = s.restrict("xy=0", &["x", "y"], b)?;
    let graph = serde_json::from_value(json!({"start":"x=0","steps":[
     {"kind":"step","from":0,"to":"x=1"},
     {"kind":"step","from":1,"to":"x=1","reason":{"rule":"multiply","factor":"z"}}]}))?;
    assert!(d.verify_chain(&graph, b).is_err());
    Ok(())
}
