; In explicit global mode, y stays declared after pop but its scoped
; assertions disappear. The final query uses y to check that it survived.
; check-sat-order: sat unsat sat
(set-option :global-declarations true)
(set-logic QF_LIA)
(declare-fun x () Int)
(assert (> x 0))
(check-sat)
(push 1)
(declare-fun y () Int)
(assert (< y 0))
(assert (= y x))
(check-sat)
(pop 1)
(assert (= x 5))
(assert (= y x))
(check-sat)
