module

public import Lean

public section

namespace Veil

/-- Returns true when running in the online environment. -/
def isVeilOnlineEnv : IO Bool := do
  return (← IO.getEnv "VEIL_ONLINE_ENV").isSome

/-- Detect the number of cores: `LEAN_NUM_THREADS` if set (this is what sizes
the Lean task pool), otherwise platform-specific detection. -/
private def detectNumCores : IO Nat := do
  if let some n := (← IO.getEnv "LEAN_NUM_THREADS") then
    if let some k := n.toNat? then
      return max 1 k
  -- Otherwise (also on a malformed value), use platform-specific detection
  if System.Platform.isWindows then
    let val ← IO.getEnv "NUMBER_OF_PROCESSORS"
    return max 1 (val.bind String.toNat? |>.getD 1)
  else
    -- Linux and other Unix-like systems (POSIX compliant)
    let output ← IO.Process.output { cmd := "getconf", args := #["_NPROCESSORS_ONLN"] }
    return max 1 (output.stdout.trimAscii.toNat?.getD 1)

initialize numCoresCache : IO.Ref (Option Nat) ← IO.mkRef none

/-- Number of cores available to this process, memoized. This must be cheap and
never throw. On detection failure this falls back to 1 (slow but safe). -/
def getNumCores : BaseIO Nat := do
  if let some n := ← numCoresCache.get then
    return n
  let n ← EIO.catchExceptions detectNumCores fun _ => pure 1
  numCoresCache.set (some n)
  return n

register_option veil.modelChecker.maxThreads : Nat := {
  defValue := 0
  descr := "The most threads a compiled `#model_check`, `#simulate` or `#temporal_check` uses \
    outside the elaborator: the `lake` that builds its binary runs at most this many jobs at \
    once, and the binary at most this many worker threads (both through `LEAN_NUM_THREADS`). \
    Without a parallel configuration, `#model_check` splits each step of its search into at most \
    this many sub-tasks. 0 means the number of cores (`LEAN_NUM_THREADS` if set)."
}

/-- How many threads model checking may use (`veil.modelChecker.maxThreads`), at most the
number of cores. -/
def modelCheckerThreads (opts : Lean.Options) : BaseIO Nat := do
  let cores ← getNumCores
  return match veil.modelChecker.maxThreads.get opts with
    | 0 => cores
    | n => min n cores

/-- The environment of a process that model checking starts: `LEAN_NUM_THREADS` set to
`modelCheckerThreads` when `veil.modelChecker.maxThreads` bounds it, so that the process sizes
its task pool (and a `lake`, its jobs) by the bound; otherwise inherited. -/
def modelCheckerThreadsEnv (opts : Lean.Options) : BaseIO (Array (String × Option String)) := do
  if veil.modelChecker.maxThreads.get opts == 0 then
    return #[]
  return #[("LEAN_NUM_THREADS", some (toString (← modelCheckerThreads opts)))]

end Veil
