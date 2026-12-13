module

public import Veil

/-! An observer receives exactly the result of its own interpreted check. -/

open Lean Elab Command Veil

veil module Observed

individual ready : Bool
individual started : Bool
#gen_state
after_init {
  ready := false
  started := false
}
action start {
  started := true
  ready := true
}
safety [started_before_ready] ready → started
#gen_spec

run_cmd do
  let observe ← `(fun _ => some (Lean.Json.str "observed"))
  let check ← `(command| #model_check interpreted {} {} (sequential := true))
  let settled ← IO.mkRef none
  let start := (← get).snapshotTasks.size
  let instanceId ← Veil.ModelChecker.Concrete.nextInstanceId.get
  Veil.elabModelCheckWithObservation (some { observe, settled }) check
  for snapshot in (← get).snapshotTasks.extract start (← get).snapshotTasks.size do
    discard <| IO.wait snapshot.task
  let some result ← settled.get | throwError "Missing observed result"
  unless result.instanceId == instanceId && result.payload == some (.str "observed") do
    throwError "Unexpected observation"

-- An IR-only run cannot produce a typed result.
set_option veil.modelChecker.irOnly true in
/-- error: A typed observation requires an explicit interpreted run. -/
#guard_msgs in
run_cmd do
  let observe ← `(fun _ => some Lean.Json.null)
  let check ← `(command| #model_check interpreted {} {})
  let settled ← IO.mkRef none
  Veil.elabModelCheckWithObservation (some { observe, settled }) check

end Observed
