module
import Lean

open Lean Elab

private def goals (ctx : ContextInfo) (mc : MetavarContext) (ids : List MVarId) :
    IO (List String) :=
  { ctx with mctx := mc }.runMetaM {} do
    ids.mapM fun id => do return (← Meta.ppGoal id).pretty

private def constants (env : Environment) (decl : Name) : Array String := Id.run do
  let some c := env.find? decl | return #[]
  let names := c.getUsedConstantsAsSet.toList.filter fun n => !n.isInternalDetail && !isAuxRecursor env n
  return (names.map toString).toArray.qsort (· < ·)

public unsafe def main (args : List String) : IO Unit := do
  let [path, mod] := args | throw <| IO.userError "expected input.lean moduleName"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input := Parser.mkInputContext (← IO.FS.readFile path) path
  let state ← IO.withStdout (← IO.getStderr) do
    let (header, ps, msgs) ← Parser.parseHeader input
    let (env, msgs) ← processHeader header {} msgs input (mainModule := mod.toName)
    let cmd := Command.mkState env msgs {}
    let cmd := { cmd with infoState := { cmd.infoState with enabled := true } }
    let result ← IO.processCommands input ps cmd
    pure result.commandState
  if state.messages.hasErrors then
    for msg in state.messages.toList do
      if msg.severity == .error then IO.eprint (← msg.toString)
    throw <| IO.userError "elaboration failed"
  for tree in state.infoState.trees do
    tree.visitM' (postNode := fun ctx info _ => do
      let .ofTacticInfo ti := info | return
      if ti.goalsBefore.isEmpty then return
      let some decl := ctx.parentDecl? | return
      let some start := ti.stx.getPos? | return
      let some stop := ti.stx.getTailPos? | return
      if start >= stop || stop.byteIdx > input.fileMap.source.utf8ByteSize then return
      let tactic := (String.Pos.Raw.extract input.fileMap.source start stop).trimAscii.toString
      if tactic.isEmpty then return
      let pos := input.fileMap.toPosition start
      IO.println <| Json.compress <| Json.mkObj [
        ("module", toJson mod), ("decl_name", toJson decl.toString),
        ("tactic", toJson tactic), ("line", toJson pos.line), ("col", toJson pos.column),
        ("goals_before", toJson (← goals ctx ti.mctxBefore ti.goalsBefore)),
        ("goals_after", toJson (← goals ctx ti.mctxAfter ti.goalsAfter)),
        ("constants_used", toJson (constants state.env decl))])
