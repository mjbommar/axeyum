(set-logic NRA)
(assert (forall ((x Real)) (>= (* x x) 0)))
(check-sat)
