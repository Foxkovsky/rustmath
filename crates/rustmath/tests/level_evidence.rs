//! The checker must be able to confirm every root level without searching.
use rustmath::{Query, Session, Status};
use serde_json::{Value, json};
type Result = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn distinct_root_levels_are_evidence_for_all_three_coordinates() -> Result {
    for (input, answer) in [
        (r"9^x-12\cdot 3^x+27=0", r"\{1,2\}"),
        (r"(\log_{2} x)^2-3\log_{2} x+2=0", r"\{2,4\}"),
        (r"(2+\sqrt{3})^x+(2-\sqrt{3})^x=4", r"\{-1,1\}"),
    ] {
        let s = Session::default();
        let b = &mut s.budget();
        let c = s.solve(input, b)?;
        assert_eq!(c.conclusion().status, Status::Certified, "{input}");
        assert_eq!(c.conclusion().solutions.as_deref(), Some(answer), "{input}");
        let mut wire: Value = serde_json::from_str(&c.export(b)?)?;
        let q = || Query::solve(&c.statement().left);
        assert_eq!(s.verify_certificate(q(), &wire.to_string(), b)?, c);
        let levels = wire["witness"]["levels"]
            .as_array()
            .ok_or("missing checked levels")?
            .clone();
        assert_eq!(levels.len(), 2, "{input}: {levels:?}");
        for replacement in [
            json!([]),
            json!([levels[0]]),
            json!([levels[1]]),
            json!([levels[1], levels[0]]),
            json!([levels[0], levels[0], levels[1]]),
            json!(["-777777777777777777", levels[0], levels[1]]),
            json!(["-1/0", levels[0], levels[1]]),
            json!(["0/2", levels[0], levels[1]]),
        ] {
            wire["witness"]["levels"] = replacement;
            assert!(
                s.verify_certificate(q(), &wire.to_string(), &mut s.budget())
                    .is_err(),
                "{wire}"
            );
        }
        wire["witness"]["levels"] = json!(["-4", levels[0], levels[1], "5"]);
        s.verify_certificate(q(), &wire.to_string(), &mut s.budget())?;
    }
    Ok(())
}

#[test]
fn levels_keep_root_multiplicity_and_poles() -> Result {
    let s = Session::default();
    for (input, answer) in [
        (r"(\log_{1/2}(x)-2)^2\le 0", r"\{\frac{1}{4}\}"),
        (r"(2\log_2(x)-1)^2=0", r"\{\sqrt{2}\}"),
        (r"\frac{(2^x-4)^2}{2^x-4}\le 0", r"(-\infty,2)"),
        (
            r"2\cdot 4^x-5\cdot 2^x+2\ge 0",
            r"(-\infty,-1] \cup [1,\infty)",
        ),
        (r"(2+\sqrt{3})^x\ge 2-\sqrt{3}", r"[-1,\infty)"),
        (r"(2+\sqrt{3})^x\le 2+\sqrt{3}", r"(-\infty,1]"),
        (r"((2+\sqrt{3})^x+(2-\sqrt{3})^x-4)^2=0", r"\{-1,1\}"),
    ] {
        let b = &mut s.budget();
        let c = s
            .solve(input, b)
            .inspect_err(|e| eprintln!("{input}: {e}"))?;
        assert_eq!(c.conclusion().solutions.as_deref(), Some(answer), "{input}");
        s.verify_certificate(Query::solve(&c.statement().left), &c.export(b)?, b)?;
    }
    Ok(())
}

#[test]
fn the_other_positive_conjugate_need_not_be_a_power() -> Result {
    let s = Session::default();
    // For B = 2+sqrt(2) the other zero of z^2-4z+2 is 2/B.
    // It is positive but is not an integer power of B.
    for (input, expected) in [
        (r"(2+\sqrt{2})^x\ge 2+\sqrt{2}", r"[1,\infty)"),
        (r"(2+\sqrt{2})^x<6+4\sqrt{2}", r"(-\infty,2)"),
        (r"2-\sqrt{2}<(2-\sqrt{2})^x", r"(-\infty,1)"),
        (r"(2+\sqrt{2})^x>-1-\sqrt{2}", r"\mathbb{R}"),
        // Normalizing the quadratic unit squares the generator, doubling the levels.
        (r"(3+2\sqrt{2})^x+(3-2\sqrt{2})^x=1154", r"\{-4,4\}"),
    ] {
        let b = &mut s.budget();
        let c = s
            .solve(input, b)
            .inspect_err(|e| eprintln!("{input}: {e}"))?;
        assert_eq!(
            c.conclusion().solutions.as_deref(),
            Some(expected),
            "{input}"
        );
        s.verify_certificate(Query::solve(&c.statement().left), &c.export(b)?, b)?;
    }
    // Here the conjugate is the actual target and must not be discarded.
    assert!(
        s.solve(r"(2+\sqrt{2})^x=2-\sqrt{2}", &mut s.budget())
            .is_err()
    );
    Ok(())
}

#[test]
fn guarded_quotients_keep_excluded_points_after_cancellation() -> Result {
    let s = Session::default();
    for (input, domain) in [
        (r"\frac{1}{\frac{1}{2^x-2^x}}=1", r"\varnothing"),
        (r"(\frac{1}{\log_2(x)-\log_2(x)})^0=1", r"\varnothing"),
        (
            r"(\frac{\log_{1/2}(x)}{\log_{1/2}(x)})^0=1",
            r"(0,1) \cup (1,\infty)",
        ),
        (r"\frac{\log_2(x)}{\log_2(x)}=1", r"(0,1) \cup (1,\infty)"),
        (r"(\log_2(x))^0=1", r"(0,1) \cup (1,\infty)"),
        (r"\frac{0}{\log_2(x)}=0", r"(0,1) \cup (1,\infty)"),
        (
            r"\frac{1}{\frac{1}{2^x-2}}=2^x-2",
            r"(-\infty,1) \cup (1,\infty)",
        ),
        (
            r"\left(\frac{2^x-2}{2^x-4}\right)^0=1",
            r"(-\infty,1) \cup (1,2) \cup (2,\infty)",
        ),
        (r"((2+\sqrt{3})^x-1)^0=1", r"(-\infty,0) \cup (0,\infty)"),
        (r"\frac{\sqrt{x}-1}{\sqrt{x}-1}=1", r"[0,1) \cup (1,\infty)"),
        (r"(\sqrt{x})^0=1", r"(0,\infty)"),
        (
            r"\frac{0}{\frac{2^x-2}{2^x-4}}=0",
            r"(-\infty,1) \cup (1,2) \cup (2,\infty)",
        ),
        (
            r"\frac{(2^x-2)(4^x-1)}{2^x-2}=4^x-1",
            r"(-\infty,1) \cup (1,\infty)",
        ),
    ] {
        let b = &mut s.budget();
        let c = s
            .solve(input, b)
            .inspect_err(|e| eprintln!("{input}: {e}"))?;
        assert_eq!(c.conclusion().domain, domain, "{input}");
        assert_eq!(c.conclusion().solutions.as_deref(), Some(domain), "{input}");
        s.verify_certificate(Query::solve(&c.statement().left), &c.export(b)?, b)?;
    }
    Ok(())
}

#[test]
fn a_cancelled_pole_still_needs_its_level() -> Result {
    let s = Session::default();
    for input in [r"\frac{0}{2^x-4}=0", r"\frac{0}{\log_2(x)-2}=0"] {
        let b = &mut s.budget();
        let c = s.solve(input, b)?;
        let mut wire: Value = serde_json::from_str(&c.export(b)?)?;
        assert!(
            wire["witness"]["levels"]
                .as_array()
                .is_some_and(|v| !v.is_empty()),
            "{input}"
        );
        wire["witness"]["levels"] = json!([]);
        assert!(
            s.verify_certificate(
                Query::solve(&c.statement().left),
                &wire.to_string(),
                &mut s.budget()
            )
            .is_err(),
            "{input}"
        );
    }
    Ok(())
}
