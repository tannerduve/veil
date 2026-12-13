import Veil

/-!
For `VerifierDischargerBound`: `#watch_dischargers` records the most invariant
dischargers (induction VCs other than `doesNotThrow`) in flight until those VCs are
done, and `#check_discharger_bound` waits for that and fails if it exceeded one, or if
it saw none run.
-/

open Lean Elab Command Veil Veil.Verifier

def isInvariantVC (m : VCMetadata) : Bool := m.isInduction && !isDoesNotThrow m

initialize mostInFlight : IO.Ref Nat ← IO.mkRef 0
initialize watching : IO.Ref (Task (Except IO.Error Unit)) ← IO.mkRef (.pure (.ok ()))

elab "#watch_dischargers" : command => do
  mostInFlight.set 0
  let read ← captureVCManager
  let task ← IO.asTask (prio := .dedicated) do
    repeat
      let mgr ← read
      let mut n := 0
      for (_, vc) in mgr.nodes do
        if isInvariantVC vc.metadata then
          for d in vc.dischargers do
            if d.task.isSome && !(← IO.hasFinished d.resultPromise.result?) then n := n + 1
      mostInFlight.modify (max · n)
      if mgr.isDoneFiltered isInvariantVC then break
      IO.sleep 1
  watching.set task

elab "#check_discharger_bound" : command => do
  -- Not `waitFilteredSync`: a request here would apply this command's bound (none).
  let _ ← IO.wait (← watching.get)
  let most ← mostInFlight.get
  if most == 0 then throwError "the watcher saw no invariant discharger run"
  if most > 1 then throwError "{most} dischargers ran at once under a bound of 1"
