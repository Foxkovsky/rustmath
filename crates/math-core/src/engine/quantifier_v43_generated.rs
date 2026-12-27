//! Independent exact counting on a grid aligned with both moving roots.
use super::{POSITIVE, REAL, count, query, solve};
use crate::canon::interval::cmp_endpoint;
use crate::{Answer, Condition, Endpoint, Expr, Opts};
use proptest::prelude::*;
use proptest::test_runner::{Config, RngSeed};

fn contains(answer: &Answer, t: i64) -> bool {
    let test = Endpoint::Finite(Expr::rat(t, 2));
    let cmp =
        |e: &Endpoint| cmp_endpoint(e, &test, &Condition::empty()).expect("rational endpoint");
    match answer {
        Answer::IntervalSet { intervals, .. } => intervals.iter().any(|i| {
            let (l, r) = (cmp(i.lower().endpoint()), cmp(i.upper().endpoint()));
            (l.is_lt() || l.is_eq() && i.lower().is_inclusive())
                && (r.is_gt() || r.is_eq() && i.upper().is_inclusive())
        }),
        Answer::RootSet { roots, .. } => roots
            .iter()
            .any(|x| cmp(&Endpoint::Finite(x.expr.clone())).is_eq()),
        _ => {
            assert!(matches!(answer, Answer::NoSolution { .. }));
            false
        }
    }
}

fn evaluate(t: i64, m: i64, n: i64, s: i64, positive: bool, op: usize, kind: usize) -> bool {
    // a=t/2, x=i/4. Both zeros lie on even i, no further than
    // |x|=13. Each nonempty open cell has a sample at odd i.
    let mut finite = 0;
    let mut infinite = false;
    let mut all = true;
    for i in (if positive { 1 } else { -56 })..=56 {
        let value = (t - 2 * s) * (i - 2 * t + 4 * m) * (i + 2 * t + 4 * n);
        let hit = [
            value == 0,
            value != 0,
            value > 0,
            value < 0,
            value >= 0,
            value <= 0,
        ][op];
        all &= hit;
        infinite |= hit && i % 2 != 0;
        finite += i32::from(hit);
    }
    let empty = finite == 0;
    [
        all,
        !empty,
        empty,
        !infinite && finite == 1,
        !infinite && finite == 2,
        infinite || finite > 2,
        !infinite && finite <= 2,
    ][kind]
}

proptest! {
    #![proptest_config(Config{cases:72,rng_seed:RngSeed::Fixed(0x4306_1227), ..Config::default()})]
    #[test]
    fn projections_agree_with_an_exhaustive_sign_grid(
        m in -3i64..=3,n in -3i64..=3,s in -3i64..=3,
        positive in any::<bool>(),op in 0_usize..6,kind in 0_usize..7
    ){
        let relation=["=","!=",">","<",">=","<="][op];
        let body=format!("(a-({s}))*(x-a+({m}))*(x+a+({n})){relation}0");
        let dom=if positive{POSITIVE}else{REAL};
        let raw=if kind<4 {
            query(["forall_rel","exists_rel","nexists_rel","exists_uniq_rel"][kind],dom,&body)
        }else{
            count(dom,&body,["=2",">2","<=2"][kind-4])
        };
        let standard=solve(&raw);
        let (direct,report)=super::super::try_solve(&standard.problem,&Opts::new()).expect("supported").expect("rational cells");
        prop_assert!(report.passed());
        prop_assert_eq!(&direct.answer,&standard.answer);
        for t in -20..=20 {
            let actual=contains(&direct.answer,t);
            prop_assert_eq!(actual,evaluate(t,m,n,s,positive,op,kind),"{} at a={}/2",raw,t);
        }
    }
}
