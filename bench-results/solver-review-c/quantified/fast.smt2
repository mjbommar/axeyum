(set-logic BV)
(assert (forall ((x (_ BitVec 4))) (= x (bvnot x))))
(check-sat)
