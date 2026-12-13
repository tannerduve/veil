import VeilTest.Regression.VerifierDischargerBoundSupport

/-!
`veil.verifier.maxParallelDischargers` bounds the dischargers running at once, and a
check uses the value in force where it is written, here only for `#check_invariants`.
-/

veil module Bounded
individual a : Bool
individual b : Bool
individual c : Bool
individual d : Bool
#gen_state
after_init { a := false; b := false; c := false; d := false }
action s1 { a := true }
action s2 { b := true }
action s3 { c := true }
action s4 { d := true }
invariant [i1] a = a
invariant [i2] b = b
invariant [i3] c = c
invariant [i4] d = d
#gen_spec
#watch_dischargers
set_option veil.verifier.maxParallelDischargers 1 in
#check_invariants
#check_discharger_bound
end Bounded
