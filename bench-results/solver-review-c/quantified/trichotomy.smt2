(set-logic LRA)
(assert (forall ((x Real)) (or (<= x 0) (> x 0))))
(check-sat)
