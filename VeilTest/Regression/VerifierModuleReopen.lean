import Veil

/-!
Reopening a module name later in the file starts a fresh, unfinalized module
rather than returning to the first one's VCs. Its verification commands must
fail explicitly instead of reporting the VCs of whichever module was prepared
last.
-/

veil module Reopened
individual x : Bool
#gen_state
after_init { x := false }
action set_x { x := true }
invariant [x_refl] x = x
#gen_spec
#check_invariants
end Reopened

veil module Between
individual y : Bool
#gen_state
after_init { y := false }
action set_y { y := true }
invariant [y_refl] y = y
#gen_spec
end Between

veil module Reopened
/-- error: The specification of module Reopened has not been finalized. Please call #gen_spec first! -/
#guard_msgs in
#check_invariants
end Reopened

/-!
A short module name inside a Lean namespace must generate and check its own
fully qualified state/specification. Reopening it starts another unfinalized
local context, just as at the root above.
-/
namespace NamespaceRegression

veil module NestedGate
individual namespaced : Bool
#gen_state
after_init { namespaced := false }
action set_namespaced { namespaced := true }
invariant [namespaced_refl] namespaced = namespaced
#gen_spec
#check_invariants
end NestedGate

veil module NestedGate
/-- error: The specification of module NamespaceRegression.NestedGate has not been finalized. Please call #gen_spec first! -/
#guard_msgs in
#check_invariants
end NestedGate

end NamespaceRegression
