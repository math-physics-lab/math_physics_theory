import DocsLatex.Project

/-!
# Export statements as LaTeX

`exportLatex docs output` writes `{name: latex}` for the declarations in `docs` (the JSON written by
`export-docs`). `latex` has:

* `vars`: the variables, e.g. `x, y \in \mathbb{R}`;
* `hyps`: the hypotheses;
* `head`: for a definition, what it defines, e.g. `(L\,y)(x)`;
* `relation`: `:=`, or `:\Longleftrightarrow` for a definition of a proposition;
* `body`: the statement or the value, as a list of formulas joined by "and".

Structure fields have a `body` only. Declarations that aren't fully covered by the rules are left
out, and listed in the output, so the site shows them as Lean code.
-/

open Lean Meta LeanTeX

namespace DocsLatex

/-- Runs `x`, failing with the constants that have no rule, if any. -/
def supported (x : LatexPrinterM α) : MetaM (Except NameSet α) := do
  let (a, st) ← (x.run { familySubscripts := false, implicationAssoc := true }).run {}
  return if st.unsupported.isEmpty then .ok a else .error st.unsupported

partial def conjuncts : Expr → List Expr
  | .app (.app (.const ``And _) p) q => conjuncts p ++ conjuncts q
  | e => [e]

/-- Splits telescope variables into declarations, grouping equal types, and hypotheses. -/
def context (xs : Array Expr) : LatexPrinterM (Array String × Array String) := do
  let mut vars : Array (Array String × Expr) := #[]
  let mut hyps := #[]
  for x in xs do
    let decl ← x.fvarId!.getDecl
    if ← isProp decl.type then hyps := hyps ++ (← (conjuncts decl.type).toArray.mapM tex)
    else
      if decl.binderInfo.isInstImplicit then markUnsupported `instBinder
      let name := nameTex decl.userName
      match vars.back? with
      | some (names, type) =>
        if type == decl.type then vars := vars.pop.push (names.push name, type)
        else vars := vars.push (#[name], decl.type)
      | none => vars := vars.push (#[name], decl.type)
  return (← vars.mapM fun (names, type) => return (← typing names type).latex.1, hyps)

def bodyTex (e : Expr) : LatexPrinterM (Array String) := do
  let cs := (conjuncts e).toArray
  if cs.size == 1 then return #[← tex e]
  -- Joined by "and" on the site: a quantifier's scope must not run on into the next one.
  cs.mapM fun c => tex c

def theoremTex (type : Expr) : MetaM (Except NameSet Json) :=
  forallTelescope type fun xs body => supported do
    let (vars, hyps) ← context xs
    return Json.mkObj [("vars", toJson vars), ("hyps", toJson hyps), ("body", toJson (← bodyTex body))]

def defTex (info : DefinitionVal) : MetaM (Except NameSet Json) :=
  lambdaTelescope info.value fun xs body => supported do
    let (vars, hyps) ← context xs
    let head := mkAppN (.const info.name (info.levelParams.map mkLevelParam)) xs
    let prop ← isProp body
    let body ← if prop then bodyTex body else (#[·]) <$> tex body
    return Json.mkObj [("vars", toJson vars), ("hyps", toJson hyps), ("head", toJson (← tex head)),
      ("relation", toJson (if prop then ":\\Longleftrightarrow" else ":=")), ("body", toJson body)]

/-- The fields of a structure, in terms of its parameters and the earlier fields. -/
def structureTex (info : InductiveVal) : MetaM (Array (Name × Except NameSet Json)) := do
  let ctor ← getConstInfoCtor info.ctors[0]!
  forallTelescope ctor.type fun xs _ => do
    let params ← supported do
      let (vars, hyps) ← context (xs.extract 0 ctor.numParams)
      return Json.mkObj [("vars", toJson vars), ("hyps", toJson hyps), ("body", toJson (#[] : Array String))]
    let fields ← (xs.extract ctor.numParams xs.size).mapM fun x => do
      let decl ← x.fvarId!.getDecl
      let latex ← supported do
        let body ← if ← isProp decl.type then bodyTex decl.type
          else (#[·.latex.1]) <$> typing #[nameTex decl.userName] decl.type
        return Json.mkObj [("body", toJson body)]
      return (info.name ++ decl.userName, latex)
    return #[(info.name, params)] ++ fields

def declTex (name : Name) : MetaM (Array (Name × Except NameSet Json)) := do
  match ← getConstInfo name with
  | .thmInfo i => return #[(name, ← theoremTex i.type)]
  | .defnInfo i =>
    if ← isInstance name then return #[]
    return #[(name, ← defTex i)]
  | .inductInfo i => if isStructure (← getEnv) name then structureTex i else return #[]
  | _ => return #[]

/-- The names of the declarations in the docs. -/
def documented (docs : Json) : Except String (Array Name) := do
  let mut names := #[]
  for mod in ← (← docs.getObjVal? "modules").getArr? do
    for m in ← (← mod.getObjVal? "members").getArr? do
      if (← m.getObjValAs? String "kind") != "moduleDoc" then
        names := names.push (← m.getObjValAs? String "name")
  return names.map String.toName

def exportLatex (docs output : System.FilePath) : MetaM Unit := do
  let names ← IO.ofExcept (Json.parse (← IO.FS.readFile docs) >>= documented)
  let mut done := #[]
  let mut skipped := 0
  for name in names do
    for (n, result) in ← declTex name do
      match result with
      | .ok json => done := done.push (n.toString, json)
      | .error missing =>
        skipped := skipped + 1
        IO.println s!"Shown as Lean: {n} (no LaTeX rule for {", ".intercalate (missing.toList.map toString)})"
  IO.FS.writeFile output (Json.mkObj done.toList).compress
  IO.println s!"Wrote LaTeX for {done.size} declarations and fields to {output}; {skipped} shown as Lean"

end DocsLatex
