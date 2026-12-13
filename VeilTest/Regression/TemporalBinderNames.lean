module

public import Veil

/-! The quantifier of a model-checked temporal property can be named `th` or `st`: Veil binds the theory
and the state of the property's atoms by names of its own. -/

veil module TemporalBinderNames

abbrev Loc := Fin 2
individual loc : Loc

after_init { loc := (0 : Loc) }

action step (l : Loc) { loc := l }

-- HOLDS: the same formula, whatever its quantifier is called
temporal (only := check) [byK] ∀ k : Loc, □ ⌜ loc = k ∨ loc ≠ k ⌝
temporal (only := check) [bySt] ∀ st : Loc, □ ⌜ loc = st ∨ loc ≠ st ⌝
temporal (only := check) [byTh] ∀ th : Loc, □ ⌜ loc = th ∨ loc ≠ th ⌝
-- FAILS: the run can step to `1`
temporal (only := check) [stStaysFails] ∀ st : Loc, □ ⌜ st = 0 → loc = st ⌝

#gen_spec

/-- info: ✅ No liveness violation (checked 1 properties, explored 5 product states) -/
#guard_msgs in
#temporal_check [byK] interpreted {}
/-- info: ✅ No liveness violation (checked 1 properties, explored 5 product states) -/
#guard_msgs in
#temporal_check [bySt] interpreted {}
/-- info: ✅ No liveness violation (checked 1 properties, explored 5 product states) -/
#guard_msgs in
#temporal_check [byTh] interpreted {}
/-- error: ❌ Violation: liveness_failure (violates: stStaysFails) -/
#guard_msgs (substring := true) in
#temporal_check [stStaysFails] interpreted {}

end TemporalBinderNames
