(set-logic LRA)
(declare-const c Real)
(assert (forall ((x Real)) (or (<= x c) (> x 1))))
(check-sat)
