/-
Driver of `stmt_check.py` and `axiom_check.py`. It imports only `Lean` and is elaborated by its
own `lean --stdin --run` invocation (its source comes on standard input, from the bytes whose
hash the calling script checked; no copy of it is written to disk), with no project module on
the search path at that time. It reads its spec as JSON from its one command-line argument,
loads the environment of the requested modules with `importModules` (environment extensions
not loaded, no initializer of the loaded modules run, no project syntax parsed), and writes one
JSON object to standard output, nothing else, a pipe that the calling script opened before any
module was loaded; no file is read or written for the spec or the result.

* `theorems`: for each requested name, its kind, universe parameters and canonical type;
* `consts`: every constant reachable from those types, transitively through the types and
  values of definitions and the types of constructors, stopping at constants whose module's
  `.olean` lies outside the spec's `projectDirs`; for each, module, `.olean`, and for package
  constants kind, universe parameters, canonical type, value (definitions, opaques),
  inductive and constructor data, and the constants it refers to;
* `axioms` (if requested): `Lean.collectAxioms` of each requested name.

With `allInModules`, only `declared` (constant → module, for every non-internal constant of
the imported modules) and their `axioms` are written.

Canonical form: every subterm that is a proof (by `Meta.isProof`) is replaced by the constant
`AUTO_PROOF` (proof irrelevance), binder names become `x`, metadata is dropped; binder kinds
and universe parameters are kept.
-/
import Lean
open Lean Meta

structure Spec where
  sysroot : String
  searchPath : Array String
  imports : Array String
  names : Array String
  projectDirs : Array String
  axioms : Bool
  /-- Axiom scan only: every non-internal constant declared in the imported modules. -/
  allInModules : Option Bool := none
  deriving FromJson

def maskProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun s => do
    if s.isSort || s.isForall then return .continue
    let pf ← try isProof s catch _ => pure false
    return if pf then .done (mkConst `AUTO_PROOF) else .continue)

def canonNames (e : Expr) : CoreM Expr :=
  Core.transform e (post := fun e => match e with
    | .lam _ ty b bi => return .done (.lam `x ty b bi)
    | .forallE _ ty b bi => return .done (.forallE `x ty b bi)
    | .letE _ ty v b nd => return .done (.letE `x ty v b nd)
    | .mdata _ e' => return .done e'
    | _ => return .done e)

def canon (e : Expr) : MetaM Expr := do canonNames (← maskProofs e)

def render (e : Expr) : String := (repr e).pretty 1000000000

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

structure St where
  done : NameSet := {}
  consts : Array (String × Json) := #[]
  oleans : Std.HashMap Name (String × Bool) := {}

def oleanOf (projectDirs : Array String) (m : Name) : StateRefT St MetaM (String × Bool) := do
  if let some r := (← get).oleans[m]? then return r
  let p ← try
      let f ← findOLean m
      pure (← IO.FS.realPath f).toString
    catch _ => pure ""
  let proj := p != "" && projectDirs.any (fun d => p.startsWith (d ++ "/"))
  modify fun s => { s with oleans := s.oleans.insert m (p, proj) }
  return (p, proj)

def describe (ci : ConstantInfo) : MetaM (Array (String × Json) × Array Expr) := do
  let ty ← canon ci.type
  let mut fs : Array (String × Json) := #[("kind", toJson (kindOf ci)),
    ("levels", toJson (ci.levelParams.map toString)), ("type", toJson (render ty))]
  let mut es := #[ty]
  match ci with
  | .defnInfo v =>
    let val ← canon v.value
    fs := fs.push ("value", toJson (render val)); es := es.push val
  | .opaqueInfo v =>
    let val ← canon v.value
    fs := fs.push ("value", toJson (render val)); es := es.push val
    fs := fs.push ("unsafe", toJson v.isUnsafe)
  | .inductInfo v =>
    fs := fs ++ #[("numParams", toJson v.numParams), ("numIndices", toJson v.numIndices),
      ("ctors", toJson (v.ctors.map toString)), ("isRec", toJson v.isRec),
      ("unsafe", toJson v.isUnsafe), ("nested", toJson v.numNested)]
    es := es ++ v.ctors.toArray.map (mkConst · [])
  | .ctorInfo v =>
    fs := fs ++ #[("induct", toJson v.induct.toString), ("cidx", toJson v.cidx),
      ("numParams", toJson v.numParams), ("numFields", toJson v.numFields)]
  | .quotInfo v => fs := fs.push ("quot", toJson (match v.kind with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"))
  | _ => pure ()
  return (fs, es)

partial def visit (env : Environment) (projectDirs : Array String) (todo : List Name) :
    StateRefT St MetaM Unit := do
  match todo with
  | [] => return
  | c :: rest =>
    if (← get).done.contains c || c == `AUTO_PROOF then return ← visit env projectDirs rest
    modify fun s => { s with done := s.done.insert c }
    let some ci := env.find? c
      | modify (fun s => { s with consts := s.consts.push (c.toString, Json.mkObj [("missing", true)]) })
        visit env projectDirs rest
    let mod := (env.getModuleIdxFor? c).map (fun i => env.header.moduleNames[i.toNat]!)
    let (olean, proj) ← match mod with
      | some m => oleanOf projectDirs m
      | none => pure ("", true)
    let mut fields : Array (String × Json) :=
      #[("module", toJson (mod.map toString)), ("olean", toJson olean), ("project", toJson proj)]
    let mut next := rest
    if proj then
      let (fs, es) ← describe ci
      let refs := es.foldl (fun acc e => acc ++ e.getUsedConstants.filter (!acc.contains ·)) #[]
      fields := fields ++ fs |>.push ("refs", toJson (refs.map toString))
      next := refs.toList ++ next
    modify fun s => { s with consts := s.consts.push (c.toString, Json.mkObj fields.toList) }
    visit env projectDirs next

def scan (spec : Spec) (env : Environment) : CoreM Json := do
  let mods := spec.imports.map String.toName
  let mut decl : Array (String × Json) := #[]
  let mut axs : Array (String × Json) := #[]
  for (c, _) in env.constants.map₁.toList do
    if c.isInternalDetail then continue
    let some i := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[i.toNat]!
    if !mods.contains m then continue
    decl := decl.push (c.toString, toJson m.toString)
    let a ← collectAxioms c
    axs := axs.push (c.toString, toJson ((a.qsort Name.lt).map toString))
  return Json.mkObj [("declared", Json.mkObj decl.toList), ("axioms", Json.mkObj axs.toList),
    ("complete", true)]

def run (spec : Spec) (env : Environment) : MetaM Json := do
  if spec.allInModules == some true then return ← scan spec env
  let mut thms : Array (String × Json) := #[]
  let mut roots : List Name := []
  for s in spec.names do
    let n := s.toName
    match env.find? n with
    | none => thms := thms.push (s, Json.null)
    | some ci =>
      let ty ← canon ci.type
      roots := ty.getUsedConstants.toList ++ roots
      let mod := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
      thms := thms.push (s, Json.mkObj [("kind", toJson (kindOf ci)),
        ("levels", toJson (ci.levelParams.map toString)), ("type", toJson (render ty)),
        ("module", toJson (mod.map toString)),
        ("refs", toJson (ty.getUsedConstants.map toString))])
  let (_, st) ← (visit env spec.projectDirs roots).run {}
  let mut axs : Array (String × Json) := #[]
  if spec.axioms then
    for s in spec.names do
      if (env.find? s.toName).isSome then
        let a ← collectAxioms s.toName
        axs := axs.push (s, toJson ((a.qsort Name.lt).map toString))
  return Json.mkObj [("theorems", Json.mkObj thms.toList), ("consts", Json.mkObj st.consts.toList),
    ("axioms", Json.mkObj axs.toList), ("complete", true)]

def main (args : List String) : IO UInt32 := do
  let [input] := args
    | IO.eprintln "usage: lean --stdin --run StmtCheckDriver.lean SPEC_JSON < StmtCheckDriver.lean"; return 2
  let spec ← IO.ofExcept <| (Json.parse input) >>= fromJson? (α := Spec)
  initSearchPath spec.sysroot (spec.searchPath.toList.map System.FilePath.mk)
  -- Default arguments: environment extensions are not loaded and no initializer is run.
  let env ← importModules (spec.imports.map fun m => { module := m.toName }) {}
  let ctx : Core.Context := { fileName := "<stmt_check>", fileMap := default,
                              maxHeartbeats := 0 }
  let (j, _) ← (run spec env).run' {} {} |>.toIO ctx { env }
  let out ← IO.getStdout
  out.putStr j.compress
  out.flush
  return 0
