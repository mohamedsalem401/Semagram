/-
The gate's checker: the last word on Lean that an agent wrote (`semagram/gate.py`, docs/loop.md).

It is our tool, not part of the library, so it may import `Lean`. `gate.py` runs it as

    lake env lean --run Gate/Check.lean

and sends one JSON request on standard input:

    {"modules": [".../Defs.olean", ".../Pinned.olean", ".../Proof_<key>.olean"],
     "statement": "<the pinned statement, as text>",
     "theorem": "<the name the prover must prove>"}

The modules are the formalizer's definitions, the module of ours that pinned the statement as
`SemagramGate.pinned`, and, for a proof, the prover's module. It prints one `Verdict` as JSON.

Nothing an agent wrote is imported here. The checker imports the library `Semagram`, the only Lean
it trusts, and reads each module above as data: its constants, and nothing else. So no macro,
notation, instance, attribute, option or initializer of an agent's module reaches this process.
Then:

1. Each module's constants are replayed through the kernel, in order. A declaration that skipped the
   kernel when it was compiled (`set_option debug.skipKernelTC true`) is refused here.
2. The statement is parsed and elaborated again, here, where the definitions are constants and
   nothing more. The kernel must find it definitionally equal to `SemagramGate.pinned`. If the
   definitions' syntax or instances changed how the statement reads, it is not.
3. If the theorem exists, the kernel must accept
   `theorem SemagramGate.proof : SemagramGate.pinned := @<theorem>`. Its axioms are then collected.
-/
import Lean

open Lean Elab

namespace SemagramGate

/-- What the gate sends. -/
structure Request where
  modules : Array String
  statement : String
  «theorem» : String
  deriving FromJson

/-- What the checker found. An empty string or `false` means nothing went wrong there. -/
structure Verdict where
  /-- The module whose constants the kernel refused, and what it said. -/
  refusedModule : String := ""
  refused : String := ""
  /-- Why the statement could not be read on the definitions' constants alone. -/
  unreadable : String := ""
  /-- The statement read here is not `SemagramGate.pinned`: both, as Lean prints them. `pinned` is
  also given when the theorem does not prove it. -/
  readsDifferently : Bool := false
  pinned : String := ""
  plain : String := ""
  /-- The theorem: whether it exists, which module declares it, and whether it proves the statement.
  `type` is its statement as Lean prints it, given when it does not. -/
  found : Bool := false
  declaredBy : String := ""
  proves : Bool := false
  type : String := ""
  axioms : Array Name := #[]
  deriving ToJson

/-- A module's own constants, read from its `.olean` as data: nothing in it runs. -/
def constantsOf (olean : System.FilePath) : IO (Std.HashMap Name ConstantInfo) := do
  let (mod, _) ← readModuleData olean
  let mut found := {}
  for name in mod.constNames, info in mod.constants do
    found := found.insert name info
  return found

/-! ## Replaying a module through the kernel

The same steps as core Lean's `Lean.Kernel.Environment.replay`, which leanchecker runs. That one
fills a kernel environment, which keeps none of the library's instances and notation, so the
statement could not be read over it. This one fills the environment the elaborator reads. -/

/-- The constants still to replay, and the environment so far. -/
structure Replay where
  constants : Std.HashMap Name ConstantInfo
  env : Environment
  /-- Names whose replay has begun, so that an inductive and its constructors are visited once. -/
  begun : NameSet := {}

abbrev ReplayM := StateRefT Replay IO

/-- Send one declaration to the kernel, which checks it before adding it. -/
def addChecked (decl : Declaration) : ReplayM Unit := do
  match (← get).env.addDeclCore 0 0 decl none with
  | .ok env => modify ({ · with env })
  | .error e => throw <| .userError s!"{decl.getNames}: {← (e.toMessageData {}).toString}"

mutual
/-- Replay `name`, after every constant of the module it uses. A name the module does not declare
is left to the kernel: it is the library's, or the kernel refuses what uses it. -/
partial def replayConstant (name : Name) : ReplayM Unit := do
  let s ← get
  let some info := s.constants[name]? | return
  if s.begun.contains name then return
  modify ({ · with begun := s.begun.insert name })
  -- Like core's replay: code the kernel never checks, and anything that uses it, stays out.
  if info.isUnsafe || info.isPartial then return
  match info with
  | .defnInfo v => replayUses info; addChecked (.defnDecl v)
  | .thmInfo v => replayUses info; addChecked (.thmDecl v)
  | .opaqueInfo v => replayUses info; addChecked (.opaqueDecl v)
  | .axiomInfo v => replayUses info; addChecked (.axiomDecl v)
  | .inductInfo v => replayInductive v
  | .ctorInfo v => replayConstant v.induct
  | .recInfo v => for n in v.all do replayConstant n
  | .quotInfo _ => throw <| .userError s!"{name}: a module may not declare the quotient"

/-- Replay what `info` uses that the module declares. -/
partial def replayUses (info : ConstantInfo) : ReplayM Unit := do
  for n in info.getUsedConstantsAsSet do replayConstant n

/-- An inductive block goes to the kernel whole, which makes its constructors and recursors. -/
partial def replayInductive (v : InductiveVal) : ReplayM Unit := do
  let constants := (← get).constants
  let mut types := []
  for n in v.all do
    let some (.inductInfo t) := constants[n]? | throw <| .userError s!"{n}: not an inductive type"
    let mut ctors := []
    for c in t.ctors do
      let some ctor := constants[c]? | throw <| .userError s!"{c}: a constructor is missing"
      ctors := ctors ++ [{ name := c, type := ctor.type : Constructor }]
    modify fun s => { s with begun := (t.ctors.foldl (·.insert ·) s.begun).insert n }
    types := types ++ [{ name := n, type := t.type, ctors : InductiveType }]
  for t in types do
    for n in t.type.getUsedConstantsAsSet do replayConstant n
    for c in t.ctors do
      for n in c.type.getUsedConstantsAsSet do replayConstant n
  addChecked (.inductDecl v.levelParams v.numParams types v.isUnsafe)
end

/-- `env` with every constant of a module replayed through the kernel. The module's constructors and
recursors must be the ones the kernel made from its inductive types. -/
def replay (constants : Std.HashMap Name ConstantInfo) (env : Environment) : IO Environment := do
  let ((), s) ← (do for (n, _) in constants do replayConstant n).run { constants, env }
  -- The kernel's own view: it also holds the recursors it made for nested inductive types.
  let kernel := s.env.toKernelEnv
  for (n, info) in constants do
    let same := match info, kernel.find? n with
      | .ctorInfo a, some (.ctorInfo b) => a == b
      | .recInfo a, some (.recInfo b) => a == b
      | .ctorInfo _, _ | .recInfo _, _ => info.isUnsafe
      | _, _ => true
    unless same do
      throw <| .userError s!"{n}: not what the kernel makes of its inductive type"
  return s.env

/-! ## Reading the statement, and the verdict -/

/-- Run `x` in a fresh `CoreM` over `env`; an error comes back as its message. -/
def runCore (env : Environment) (x : CoreM α) : IO (Except String α) := do
  let ctx : Core.Context := { fileName := "<gate>", fileMap := default }
  try
    let (a, _) ← x.toIO ctx { env }
    return .ok a
  catch e =>
    return .error (toString e)

/-- How Lean prints `e`, for a message. -/
def display (env : Environment) (e : Expr) : IO String := do
  match ← runCore env (Meta.MetaM.run' do return toString (← PrettyPrinter.ppExpr e)) with
  | .ok text => return text
  | .error _ => return toString e

/-- The statement, parsed and elaborated as a proposition in `env`. -/
def readStatement (env : Environment) (statement : String) : IO (Except String Expr) := do
  match Parser.runParserCategory env `term statement with
  | .error why => return .error why
  | .ok stx =>
    runCore env <| Meta.MetaM.run' <| Term.TermElabM.run' do
      let e ← Term.elabTermEnsuringType stx (some (mkSort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar || e.hasFVar then
        throwError "it leaves something for Lean to infer, such as a universe level"
      return e

/-- `env` with `theorem <name> : <type> := <value>`, if the kernel accepts it. -/
def withTheorem (env : Environment) (name : Name) (levels : List Name) (type value : Expr) :
    Option Environment :=
  match env.addDeclCore 0 0 (.thmDecl { name, levelParams := levels, type, value }) none with
  | .ok env => some env
  | .error _ => none

/-- The steps the module docstring lists. -/
def check (request : Request) : IO Verdict := do
  let mut env ← importModules #[{ module := `Semagram }] {} (loadExts := true)
  let theoremName := request.«theorem».toName
  let mut verdict : Verdict := {}
  for path in request.modules do
    let file : System.FilePath := path
    let module := file.fileStem.getD path
    let constants ← constantsOf file
    try
      env ← replay constants env
    catch e =>
      return { verdict with refusedModule := module, refused := toString e }
    if constants.contains theoremName then
      verdict := { verdict with declaredBy := module }
  let some (.defnInfo pinned) := env.find? `SemagramGate.pinned
    | return { verdict with unreadable := "no module pinned the statement" }
  let levels := pinned.levelParams
  let plain ← match ← readStatement env request.statement with
    | .error why => return { verdict with unreadable := why }
    | .ok plain => pure plain
  -- `rfl : plain = plain`, stated as `pinned = plain`: the kernel accepts it only if they are equal.
  let prop := mkSort .zero
  let same := mkApp3 (mkConst ``Eq [.one]) prop pinned.value plain
  let refl := mkApp2 (mkConst ``Eq.refl [.one]) prop plain
  if (withTheorem env `SemagramGate.reads levels same refl).isNone then
    return { verdict with
      readsDifferently := true, pinned := ← display env pinned.value, plain := ← display env plain }
  let some info := env.find? theoremName | return verdict
  verdict := { verdict with found := true }
  let params := levels.map .param
  let proof := withTheorem env `SemagramGate.proof levels (mkConst `SemagramGate.pinned params)
    (mkConst theoremName params)
  let some proved := proof
    | return { verdict with type := ← display env info.type, pinned := ← display env pinned.value }
  match ← runCore proved (collectAxioms `SemagramGate.proof) with
  | .ok axioms => return { verdict with proves := true, axioms }
  | .error why => return { verdict with refused := s!"its axioms could not be collected: {why}" }

end SemagramGate

open SemagramGate in
/-- Read the request, check it, print the verdict. It is `unsafe` only to run the library's own
initializers: no agent's module is imported, so none of theirs can run. -/
unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let input ← (← IO.getStdin).readToEnd
  match Json.parse input >>= fromJson? with
  | .error why =>
    IO.eprintln s!"the gate's checker could not read its request: {why}"
    return 2
  | .ok (request : Request) =>
    IO.println (toJson (← check request)).compress
    return 0
