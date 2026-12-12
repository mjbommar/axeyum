(set-logic LIA)
(assert (forall ((x Int)) (> (+ x 3) x)))
(check-sat)
