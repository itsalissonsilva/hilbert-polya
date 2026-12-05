import Lean

/-! Inspect native declarations read from private-mode imports. Exit 0 for an exhausted
closure, 2 for a forbidden dependency, and 3 for missing data or an unapproved axiom.
This tool introduces no declarations to the environment being audited. -/

open Lean

namespace ProofDependencyAudit

structure Node where
  name : Name
  parent : Nat
  edge : String
  deriving Inhabited

abbrev Refs := Array (Name × String)

private def exprRefs (e : Expr) (edge : String) (refs : Refs) : IO Refs := do
  let collect : StateRefT Refs IO Unit := e.forEach fun
    | .const n _ | .proj n _ _ => modify (·.push (n, edge))
    | _ => pure ()
  return (← collect.run refs).2

private def directRefs (v : ConstantInfo) : IO Refs := do
  let mut r : Refs := #[]
  if let some e := v.value? (allowOpaque := true) then
    r ← exprRefs e "value" r
  r ← exprRefs v.type "type" r
  match v with
  | .inductInfo i =>
    for n in i.all ++ i.ctors do r := r.push (n, "inductive block")
  | .ctorInfo i => r := r.push (i.induct, "constructor parent")
  | .recInfo i =>
    for n in i.all do r := r.push (n, "recursor parent")
    for rule in i.rules do
      r := r.push (rule.ctor, "recursor constructor")
      r ← exprRefs rule.rhs "recursor rule" r
  | _ => pure ()
  return r

private def showPath (nodes : Array Node) (last : Nat) : IO Unit := do
  let mut path := #[]
  let mut i := last
  while true do
    let node := nodes[i]!
    path := path.push node
    if i == 0 then break
    i := node.parent
  for node in path.reverse do IO.println s!"  [{node.edge}] {node.name}"

private def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

private def reviewZeroStatement (n : Name) : Bool :=
  let spelling := n.toString.toLower.replace "_" ""
  ["zerofree", "riemannhypothesis", "zerosonline", "everycharacter", "criticalline"].any
    (fun marker : String => spelling.contains marker)

def audit (env : Environment) (root : Name) (denied : NameHashSet) : IO UInt32 := do
  let kernel := env.checked.get
  unless kernel.find? root |>.isSome do
    IO.println s!"INCOMPLETE: missing root {root}"
    return 3
  let mut seen : NameHashSet := ({} : NameHashSet).insert root
  let mut nodes : Array Node := #[⟨root, 0, "root"⟩]
  let mut pending : Option (Nat × String) := none
  let mut visitedAxioms : Array Name := #[]
  let mut i := 0
  while i < nodes.size do
    let parent := i
    let n := nodes[i]!.name
    i := i + 1
    if denied.contains n then
      IO.println s!"FORBIDDEN: {n} reached after inspecting {i} declarations"
      showPath nodes parent
      return 2
    if reviewZeroStatement n then
      let node := nodes[parent]!
      IO.println s!"REVIEW: {nodes[node.parent]!.name} [{node.edge}] {n}"
    let some v := kernel.find? n | do
      if pending.isNone then pending := some (parent, s!"missing declaration {n}")
      continue
    if let .axiomInfo _ := v then
      visitedAxioms := visitedAxioms.push n
      if !allowedAxioms.contains n && pending.isNone then
        pending := some (parent, s!"unexpected axiom {n}")
    for (child, edge) in ← directRefs v do
      unless seen.contains child do
        seen := seen.insert child
        nodes := nodes.push ⟨child, parent, edge⟩
  if let some (idx, reason) := pending then
    IO.println s!"INCOMPLETE: {reason}"
    showPath nodes idx
    return 3
  IO.println s!"CLEAR: exhausted {i} declarations from {root}; no listed endpoint reached"
  IO.println s!"Reachable axioms: {visitedAxioms.toList}"
  return 0

private def readPolicy (ruleFile : System.FilePath) : IO NameHashSet := do
  let lines := (← IO.FS.readFile ruleFile).splitOn "\n"
  let mut denied : NameHashSet := {}
  for line in lines do
    let entry := line.trimAscii.toString
    unless entry.isEmpty || entry.startsWith "#" do denied := denied.insert entry.toName
  if denied.isEmpty then throw <| IO.userError "empty endpoint list"
  return denied

def auditRoots (env : Environment) (ruleFile : System.FilePath) (roots : List Name) : IO UInt32 := do
  if roots.isEmpty then throw <| IO.userError "at least one root is required"
  let denied ← readPolicy ruleFile
  let mut worst := 0
  for decl in roots do
    IO.println s!"Auditing {decl}"
    let result ← audit env decl denied
    IO.println s!"Result for {decl}: {result}"
    worst := max result worst
  return worst

def run (args : List String) : IO UInt32 := do
  let moduleName :: ruleFile :: roots := args | do
    IO.eprintln "Usage: lean --run ProofDependencyAudit.lean MODULE DENYLIST ROOT [ROOT ...]"
    return 3
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := moduleName.toName }] {} (level := .private)
  auditRoots env ruleFile (roots.map String.toName)

end ProofDependencyAudit

def main (args : List String) : IO UInt32 := do
  try ProofDependencyAudit.run args
  catch e =>
    IO.eprintln s!"INCOMPLETE: {e}"
    return 3
