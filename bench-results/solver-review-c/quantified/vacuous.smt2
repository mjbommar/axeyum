(set-logic LIA)
(declare-const c Int)
(assert (forall ((x Int)) (>= (+ x c) x)))
(check-sat)
