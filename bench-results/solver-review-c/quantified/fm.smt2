(set-logic LRA)
(assert (forall ((x Real)) (and (>= x 0) (<= x 10))))
(check-sat)
