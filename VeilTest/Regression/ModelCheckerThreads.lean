module

public import Veil

/-!
`veil.modelChecker.maxThreads` bounds what a compiled check starts outside the elaborator: the
`lake` that builds its binary and the binary itself get `LEAN_NUM_THREADS` set to the bound, and
`#model_check` without a parallel configuration splits its search into at most that many
sub-tasks. 0, the default, leaves them all to the number of cores, as before.
-/

open Lean Elab Command Veil

/-! With one core, a bound of one thread is also the default, and nothing below could tell them apart:
runtime CI builds this module with `LEAN_NUM_THREADS=4`. -/
run_cmd do
  unless (← getNumCores) > 1 do
    throwError "ModelCheckerThreads needs more than one core: set LEAN_NUM_THREADS to at least 2"

/-- The three things the bound reaches, as `#model_check`, `#simulate` and `#temporal_check` start
them: the nested `lake` that builds the binary, the binary, and `#model_check`'s default parallel
configuration. -/
meta def startedWith (opts : Options) :
    BaseIO (IO.Process.SpawnArgs × IO.Process.SpawnArgs × ModelChecker.ParallelConfig) := do
  let build ← ExecutionWorkflow.modelCheckBuildProcess opts ⟨"lake"⟩ ⟨"Model.lean"⟩ ⟨"build"⟩
  let binary ← ExecutionWorkflow.compiledBinaryProcess opts ⟨"build/bin"⟩ #["1", "20", "1"]
  return (build, binary, ← defaultParallelConfig opts)

/--
info: bounded: 1
build: lake [script, run, veilModelCheckBuild, Model.lean, build] #[("LEAN_NUM_THREADS", some "1")]
binary: build/bin [1, 20, 1] #[("LEAN_NUM_THREADS", some "1")]
sub-tasks: 1
-/
#guard_msgs in
set_option veil.modelChecker.maxThreads 1 in
run_cmd do
  let opts ← getOptions
  let (build, binary, parallel) ← startedWith opts
  logInfo m!"bounded: {← modelCheckerThreads opts}\n\
    build: {build.cmd} {build.args} {repr build.env}\n\
    binary: {binary.cmd} {binary.args} {repr binary.env}\n\
    sub-tasks: {parallel.numSubTasks}"

-- Unbounded, the processes inherit `LEAN_NUM_THREADS` and the search splits by the core count.
/-- info: unbounded: true, build env: #[], binary env: #[], sub-tasks by the cores: true -/
#guard_msgs in
run_cmd do
  let opts ← getOptions
  let cores ← getNumCores
  let (build, binary, parallel) ← startedWith opts
  logInfo m!"unbounded: {(← modelCheckerThreads opts) == cores}, build env: {repr build.env}, \
    binary env: {repr binary.env}, sub-tasks by the cores: {parallel.numSubTasks == cores}"

/-- info: above the cores: true, sub-tasks: true -/
#guard_msgs in
set_option veil.modelChecker.maxThreads 100000 in
run_cmd do
  let opts ← getOptions
  let cores ← getNumCores
  let (_, _, parallel) ← startedWith opts
  logInfo m!"above the cores: {(← modelCheckerThreads opts) == cores}, \
    sub-tasks: {parallel.numSubTasks == cores}"

veil module ModelCheckerThreads

type node
relation active : node → Bool

#gen_state

after_init { active N := false }

action activate (n : node) { active n := true }
action deactivate (n : node) { active n := false }

invariant true

#gen_spec

-- Built by a `lake` that runs one job, and run on one worker thread.
/-- info: ✅ No violation (explored 4 states) -/
#guard_msgs(info, drop warning) in
set_option veil.modelChecker.maxThreads 1 in
#model_check compiled { node := Fin 2 } {}

end ModelCheckerThreads
