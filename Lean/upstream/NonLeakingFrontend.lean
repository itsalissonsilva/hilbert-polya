import Lean.Elab.Frontend
import Lean.Linter.PersistentLintLog
import Lean.Compiler.Options

open Lean Lean.Elab Lean.Language

/- The two small tree traversals follow Lean 4.33.1's Elab.Frontend and
   Language.Lean. The parser, command tasks, diagnostic reporter, kernel,
   linter and object serializer are the compiler's normal implementations. -/
private partial def lastState (s : Language.Lean.CommandParsedSnapshot) : Command.State :=
  match s.nextCmdSnap? with
  | some next => lastState next.get
  | none => s.elabSnap.resultSnap.get.cmdState

private partial def commandLints (t : SnapshotTree) (stx? : Option Syntax)
    (acc : Array (Option Syntax × MessageLog)) : Array (Option Syntax × MessageLog) :=
  t.children.foldl (init := acc.push (stx?, t.element.diagnostics.msgLog)) fun a c =>
    commandLints c.get (c.stx? <|> stx?) a

private def reportHeader (msgs : MessageLog) (opts : Options) : IO Bool := do
  let tree : SnapshotTree :=
    ⟨{ diagnostics := ← Snapshot.Diagnostics.ofMessageLog msgs }, #[]⟩
  tree.runAndReport opts

private def stage (message : String) : IO Unit := do
  let out ← IO.getStderr
  out.putStrLn s!"[frontend] {message}"
  out.flush

private unsafe def warmInitializers (mods : List String) (opts : Options) : IO Unit := do
  unless mods.isEmpty do
    stage s!"warm {mods}"
    enableInitializersExecution
    let imports : Array Import := mods.toArray.map fun m => { module := m.toName }
    let warm ← importModules imports opts (trustLevel := 0) (leakEnv := true)
      (loadExts := true) (level := .private)
    stage s!"warm complete ({warm.header.modules.size} modules)"
    -- Only the stock process-global initializer registrations are reused.
    -- No declaration or Environment from this call is passed to the target.

private unsafe def compileOne (source moduleName output mode : String) (warm : List String) : IO UInt32 := do
  initSearchPath (← getBuildDir)
  let mut opts : Options := {}
  opts := opts.set `maxHeartbeats (4000000 : Nat)
  match mode with
  | "published" =>
    opts := ((opts.setBool `autoImplicit false).setBool `relaxedAutoImplicit false).set
      `maxSynthPendingDepth (3 : Nat)
  | "local" => pure ()
  | _ => throw <| IO.userError "option mode must be published or local"
  opts := Elab.async.setIfNotSet (Lean.internal.cmdlineSnapshots.setIfNotSet opts true) true
  let ctx := Parser.mkInputContext (← IO.FS.readFile source) source
  let (orig, ps, parseMsgs) ← Parser.parseHeader ctx
  if ← reportHeader parseMsgs opts then return 1
  let head : Elab.HeaderSyntax := ⟨orig.raw.unsetTrailing⟩
  warmInitializers warm opts
  stage s!"import {moduleName}"
  enableInitializersExecution
  let (env, msgs) ← Elab.processHeaderCore head.startPos head.imports head.isModule
    opts {} ctx (trustLevel := 0) (leakEnv := false) (mainModule := moduleName.toName)
    (headerStx? := head) (origHeaderStx? := orig)
  if ← reportHeader msgs opts then return 1
  opts ← Language.Lean.reparseOptions opts
  stage s!"commands {moduleName}"
  let state := { Command.mkState env msgs opts with infoState.enabled := true }
  let first := (← Language.Lean.processCommands ctx ps state).get
  let tree := toSnapshotTree first
  if ← tree.runAndReport opts then return 1
  let final := lastState first
  let env ← Linter.recordLints ctx.fileMap final.env (commandLints tree none #[])
  writeModule (writeIR := !Compiler.compiler.postponeCompile.get final.scopes[0]!.opts)
    env output
  stage s!"accepted {moduleName}"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | source :: moduleName :: output :: mode :: warm => compileOne source moduleName output mode warm
  | _ => throw <| IO.userError "usage: <source.lean> <module.name> <output.olean> <published|local> [warm module ...]"
