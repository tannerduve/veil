import Veil

/-!
A fixed index of a state assignment is elaborated against the component's
domain type, so an enum constructor named like a global (`read`, which Lean
core exports as `MonadReader.read`) is not ambiguous, even after a `require`
that quantifies over a binder.
-/

veil module EnumConstructorIndex

type res
enum kind = {read, write}

relation held (r : res) (k : kind)

#gen_state

after_init {
  held R K := false
}

action acquire (r : res) {
  require ∀ (k : kind), ¬ held r k
  held r read := true
}

invariant [read_or_not] held R read ∨ ¬ held R read

#gen_spec

end EnumConstructorIndex
