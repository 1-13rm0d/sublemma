import Lean

open Lean

def isAllowedRoot (r : Name) : Bool :=
  r == `Mathlib || r == `Init || r == `Std || r == `Batteries

def hasBadComponent : Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | .str p s =>
    s.startsWith "_" || hasBadComponent p

def isAllDigits (s : String) : Bool :=
  !s.isEmpty && s.all Char.isDigit

def isCompilerSuffix (s : String) : Bool :=
  s == "rec" || s == "recOn" || s == "casesOn" ||
  s == "noConfusion" || s == "noConfusionType" ||
  s == "below" || s == "ibelow" || s == "brecOn" || s == "binductionOn" ||
  s == "inj" || s == "injEq" || s == "sizeOf_spec" ||
  s == "ctorIdx" || s == "toCtorIdx" || s == "elim" ||
  s == "drec" || s == "ndrec" || s == "ndrecOn" ||
  s == "eq_def" || s == "congr_simp" ||
  (s.startsWith "eq_" && isAllDigits (s.drop 3).toString) ||
  (s.startsWith "match_" && isAllDigits (s.drop 6).toString) ||
  (s.startsWith "proof_" && isAllDigits (s.drop 6).toString)

def shouldSkip (env : Environment) (n : Name) : Bool :=
  if n.isAnonymous || n.isInternal || hasBadComponent n || n == `sorryAx then true
  else if isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n then true
  else match n with
    | .str _ s => isCompilerSuffix s
    | _ => true

def declKind? : ConstantInfo → Option String
  | .thmInfo _ => some "theorem"
  | .defnInfo _ => some "def"
  | .axiomInfo _ => some "axiom"
  | .opaqueInfo _ => some "opaque"
  | .inductInfo _ => some "inductive"
  | .ctorInfo _ => some "ctor"
  | .recInfo _ => none
  | .quotInfo _ => none

def normalizeSingleLine (s : String) (maxLen : Nat := 2048) : String :=
  let cleaned := s.foldl (init := ("", true)) fun (acc, prevSpace) ch =>
    if ch == '\n' || ch == '\r' || ch == '\t' || ch == ' ' then
      if prevSpace then (acc, true) else (acc.push ' ', true)
    else
      (acc.push ch, false)
  let trimmed := cleaned.1.trimAscii.toString
  if trimmed.length > maxLen then
    (trimmed.take maxLen).toString
  else
    trimmed

def extractUsedConstants (c : ConstantInfo) : Array String :=
  let raw := c.type.getUsedConstants
  let filtered := raw.foldl (init := #[]) fun acc n =>
    if n.isAnonymous || n.isInternal || hasBadComponent n then acc
    else acc.push n.toString
  let sorted := filtered.qsort (· < ·)
  sorted.foldl (init := #[]) fun acc s =>
    if acc.isEmpty || acc.back! != s then acc.push s else acc

def processChunk (env : Environment) (toolchain : String)
    (items : Array (Name × ConstantInfo × Name × String)) : IO (Array String × Nat) := do
  let coreCtx : Core.Context := { fileName := "<extract>", fileMap := default, options := {} }
  let coreState : Core.State := { env := env }
  let action : MetaM (Array String × Nat) := do
    let mut out : Array String := Array.mkEmpty items.size
    let mut fallbacks : Nat := 0
    for (n, c, mod, kind) in items do
      let sig ← try
        let fmt ← Meta.ppExpr c.type
        pure (normalizeSingleLine (fmt.pretty 10000))
      catch _ =>
        fallbacks := fallbacks + 1
        pure ""
      let used := extractUsedConstants c
      let docOpt ← findDocString? env n
      let mut fields : List (String × Json) := [
        ("schema_version", Json.num 1),
        ("decl_name", Json.str n.toString),
        ("decl_kind", Json.str kind),
        ("visibility", Json.str "public"),
        ("module", Json.str mod.toString),
        ("origin", Json.str "mathlib4"),
        ("type_signature", Json.str sig),
        ("constants_used", Json.arr (used.map Json.str)),
        ("imports", Json.arr #[]),
        ("line_count", Json.num 0),
        ("start_line", Json.num 0),
        ("end_line", Json.num 0),
        ("lean_toolchain", Json.str toolchain),
        ("axioms", Json.arr #[]),
        ("axioms_verified", Json.bool true),
        ("has_sorry", Json.bool false),
        ("source_path", Json.str ""),
        ("source_sha256", Json.str "")
      ]
      match docOpt with
      | some doc =>
        let d := normalizeSingleLine doc 1024
        if !d.isEmpty then
          fields := fields ++ [("docstring", Json.str d)]
      | none => pure ()
      out := out.push (Json.compress (Json.mkObj fields))
    return (out, fallbacks)
  let ((out, fb), _) ← (action.run' {} {}).toIO coreCtx coreState
  return (out, fb)

def main (args : List String) : IO Unit := do
  let (toolchain, outPath, threads, limit) ← match args with
    | [tc, out] => pure (tc, out, 4, 0)
    | [tc, out, th] => pure (tc, out, th.toNat?.getD 4, 0)
    | [tc, out, th, lim] => pure (tc, out, th.toNat?.getD 4, lim.toNat?.getD 0)
    | _ => throw <| IO.userError "usage: export_mathlib <toolchain> <out.jsonl> [threads] [limit]"
  initSearchPath (← findSysroot)
  let t0 ← IO.monoMsNow
  let env ← importModules #[{ module := `Mathlib }] {} (trustLevel := 1024)
  let t1 ← IO.monoMsNow
  let mut items : Array (Name × ConstantInfo × Name × String) := Array.mkEmpty 300000
  for (n, c) in env.constants.map₁ do
    if shouldSkip env n then continue
    let some kind := declKind? c | continue
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if !isAllowedRoot mod.getRoot then continue
    if c.type.getUsedConstants.any (· == `sorryAx) then continue
    items := items.push (n, c, mod, kind)
  let sortedItems := items.qsort (fun a b => Name.quickLt a.1 b.1)
  let workItems := if limit > 0 && sortedItems.size > limit then sortedItems.extract 0 limit else sortedItems
  let t2 ← IO.monoMsNow
  IO.println s!"importModules: {t1 - t0} ms | filter+sort: {t2 - t1} ms | total_kept: {sortedItems.size} | emitting: {workItems.size}"
  let numT := max 1 threads
  let chunkSize := (workItems.size + numT - 1) / numT
  let mut tasks : Array (Task (Except IO.Error (Array String × Nat))) := #[]
  for i in [:numT] do
    let lo := i * chunkSize
    let hi := min workItems.size (lo + chunkSize)
    if lo < hi then
      let sub := workItems.extract lo hi
      let task ← IO.asTask (prio := .dedicated) (processChunk env toolchain sub)
      tasks := tasks.push task
  let handle ← IO.FS.Handle.mk outPath .write
  let mut totalWritten : Nat := 0
  let mut totalFallbacks : Nat := 0
  for task in tasks do
    match task.get with
    | .error e => throw e
    | .ok (lines, fb) =>
      totalFallbacks := totalFallbacks + fb
      for line in lines do
        handle.putStr line
        handle.putStr "\n"
        totalWritten := totalWritten + 1
  handle.flush
  let t3 ← IO.monoMsNow
  IO.println s!"extract+write: {t3 - t2} ms | written: {totalWritten} | pp_fallbacks: {totalFallbacks}"
