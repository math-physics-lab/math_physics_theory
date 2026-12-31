import MathPhysicsTheory
import DocsLatex.Rules

/-!
# LaTeX notation for this library

By default a structure field `P.w` prints as `w_P`, and other definitions as
`IsEigenfunction(P, λ, X)`, with the name linked to its docs. The rules below give a definition its
own notation; add one here when a new definition has a conventional symbol.
-/

open Lean Meta LeanTeX
open scoped MkAppNMacro

namespace DocsLatex

/-- Links `tex` to the docs of `n`: the site resolves the `decl:` address. -/
def link (n : Name) (tex : String) : String :=
  "\\href{decl:" ++ n.toString ++ "}{" ++ tex ++ "}"

def isLibrary (n : Name) : Bool := n.getRoot == `MathPhysicsTheory

def shortName : Name → String
  | .str _ s => s
  | n => nameString n

/-- The name of a library constant: a word upright, a letter as a symbol. -/
def constTex (n : Name) : LatexData :=
  -- There are four structures called `Operator`.
  let s := if n.getPrefix.getPrefix == `MathPhysicsTheory.BoundaryConditions && shortName n == "Operator"
    then shortName n.getPrefix ++ ".Operator" else shortName n
  let base := (splitSubscript s).1
  if base.length ≤ 1 then symbol s
  else .atomString ("\\operatorname{" ++ String.join (base.toList.map charTex) ++ "}")

/-- Constants of the library that no rule covers. -/
def libraryApp (e : Expr) : LatexPrinterM LatexData := do
  let .const n _ := e.getAppFn | failure
  let args := e.getAppArgs
  let env ← getEnv
  unless isLibrary n do failure
  unless (latexPPAppAttribute.getValues env (`const ++ n)).isEmpty do failure
  if let some info := env.getProjectionFnInfo? n then
    if h : info.numParams < args.size then
      let type ← inferType (mkAppN e.getAppFn (args.extract 0 (info.numParams + 1)))
      return ← symbolApp (shortName n) type [← tex args[info.numParams]]
        (args.extract (info.numParams + 1) args.size)
  let kinds ← getParamKinds e
  let mut shown := #[]
  for arg in args, kind in kinds do
    if kind.bInfo.isExplicit then
      -- What a proof argument stands for has to come from a rule.
      if ← isProof arg then markUnsupported n
      shown := shown.push arg
  if let some (.ctorInfo c) := env.find? n then
    -- A structure value: `(p = …, q = …)`.
    let fields := getStructureFields env c.induct
    let vals := args.extract c.numParams args.size
    let parts ← (fields.zip vals).filterMapM fun (f, v) => do
      if ← isProof v then return none
      return some ((symbol (nameString f)).latex.1 ++ " = " ++ (← tex v))
    return .atomString ("(" ++ ",\\ ".intercalate parts.toList ++ ")")
  return applyTo (.atomString (link n (constTex n).latex.1)) (← shown.mapM latexPP)

latex_pp_rules (kind := app) | e => libraryApp e
latex_pp_rules (kind := const) | e => libraryApp e

open MathPhysicsTheory MathPhysicsTheory.SturmLiouville

/-! ### Problems and operators -/

latex_pp_app_rules (const := Problem.Ba)
  | _, #[P] => return .atomString ("B^{a}_{" ++ (← tex P) ++ "}")
latex_pp_app_rules (const := Problem.Bb)
  | _, #[P] => return .atomString ("B^{b}_{" ++ (← tex P) ++ "}")
latex_pp_app_rules (const := InverseProblem.Ba)
  | _, #[I] => return .atomString ("B^{a}_{" ++ (← tex I) ++ "}")
latex_pp_app_rules (const := InverseProblem.Bb)
  | _, #[I] => return .atomString ("B^{b}_{" ++ (← tex I) ++ "}")

/-- `p_P` for `P.L.p`: a problem has one operator. -/
latex_pp_app_rules (const := Operator.p)
  | _, #[mkAppN (.const ``Problem.L _) #[P]] => return symbol "p" [← tex P]
  | _, #[L] => return symbol "p" [← tex L]
latex_pp_app_rules (const := Operator.q)
  | _, #[mkAppN (.const ``Problem.L _) #[P]] => return symbol "q" [← tex P]
  | _, #[L] => return symbol "q" [← tex L]

/-- An operator applied to a function, `(L y)`; within a set, `(L|_{s} y)`. -/
def operatorApp (n : Name) (op : Expr) (s? : Option Expr) (y : Expr) : LatexPrinterM LatexData := do
  let within ← match s? with
    | some s => pure ("|_{" ++ (← tex s) ++ "}")
    | none => pure ""
  let y := (← latexPP y).protect 80
  return .atomString (link n ((← latexPP op).latex.1 ++ within)) ++
    LatexData.nonAssocOp "\\," 80 ++ y

latex_pp_app_rules (const := Operator.apply)
  | _, #[L, y] => operatorApp ``Operator.apply L none y
latex_pp_app_rules (const := Operator.applyOn)
  | _, #[L, s, y] => operatorApp ``Operator.applyOn L (some s) y
latex_pp_app_rules (const := BoundaryConditions.Robin.Operator.apply)
  | _, #[B, s, y] => operatorApp ``BoundaryConditions.Robin.Operator.apply B (some s) y
latex_pp_app_rules (const := BoundaryConditions.Dirichlet.Operator.apply)
  | _, #[B, s, y] => operatorApp ``BoundaryConditions.Dirichlet.Operator.apply B (some s) y
latex_pp_app_rules (const := BoundaryConditions.Neumann.Operator.apply)
  | _, #[B, s, y] => operatorApp ``BoundaryConditions.Neumann.Operator.apply B (some s) y

/-! ### Eigenvalues -/

/-- `λ_n(P)`, with the problem so it can't be mistaken for a variable `λₙ`. -/
latex_pp_app_rules (const := Eigenvalues.eigenvalues)
  | _, #[P, n] => do
    let sym := link ``Eigenvalues.eigenvalues ("\\lambda_{" ++ (← tex n) ++ "}")
    return applyTo (.atomString sym) #[← latexPP P]
/-- The whole sequence. -/
latex_pp_app_rules (const := Eigenvalues.eigenvalues)
  | _, #[P] => do
    let sym := link ``Eigenvalues.eigenvalues "\\lambda_{n}"
    return .atomString ("\\{" ++ sym ++ "(" ++ (← tex P) ++ ")\\}_{n \\in \\mathbb{N}}")
latex_pp_app_rules (const := Eigenvalues.eigenvalueSet)
  | _, #[P] => return applyTo (.atomString (link ``Eigenvalues.eigenvalueSet "\\Lambda")) #[← latexPP P]
latex_pp_app_rules (const := Eigenvalues.fourierCoeff)
  | _, #[P, X, f] => do
    let sym := link ``Eigenvalues.fourierCoeff "c"
    return applyTo (.atomString sym) #[← latexPP P, ← latexPP X, ← latexPP f]

/-! ### The space `L²(w)` -/

latex_pp_app_rules (const := Eigenvalues.weightMeasure)
  | _, #[P] => return .atomString (link ``Eigenvalues.weightMeasure "\\mu" ++ "_{" ++ (← tex P) ++ "}")
latex_pp_app_rules (const := Eigenvalues.L2w)
  | _, #[P] => return .atomString (link ``Eigenvalues.L2w "L^2" ++ "(w_{" ++ (← tex P) ++ "})")
/-- The proof argument of `toBCF` and `toL2` is the continuity of `f`. -/
latex_pp_app_rules (const := Eigenvalues.toBCF)
  | _, #[_, f, _] => return applyTo (.atomString (link ``Eigenvalues.toBCF "\\operatorname{toBCF}")) #[← latexPP f]
latex_pp_app_rules (const := Eigenvalues.toL2)
  | _, #[_, f, _] => return applyTo (.atomString (link ``Eigenvalues.toL2 "\\operatorname{toL2}")) #[← latexPP f]

/-! ### Green's functions -/

latex_pp_app_rules (const := Eigenvalues.GreenPairs.ua)
  | _, #[_, g] => return .atomString ("u^{a}_{" ++ (← tex g) ++ "}")
latex_pp_app_rules (const := Eigenvalues.GreenPairs.va)
  | _, #[_, g] => return .atomString ("v^{a}_{" ++ (← tex g) ++ "}")
latex_pp_app_rules (const := Eigenvalues.GreenPairs.ub)
  | _, #[_, g] => return .atomString ("u^{b}_{" ++ (← tex g) ++ "}")
latex_pp_app_rules (const := Eigenvalues.GreenPairs.vb)
  | _, #[_, g] => return .atomString ("v^{b}_{" ++ (← tex g) ++ "}")
latex_pp_app_rules (const := Eigenvalues.GreenPairs.kernel)
  | _, #[_, g] => return .atomString (link ``Eigenvalues.GreenPairs.kernel "G" ++ "_{" ++ (← tex g) ++ "}")
latex_pp_app_rules (const := Eigenvalues.GreenPairs.op)
  | _, #[_, g, h] => return .atomString (link ``Eigenvalues.GreenPairs.op "\\mathcal{G}" ++ "_{" ++ (← tex g) ++ "}")
      ++ LatexData.nonAssocOp "\\," 80 ++ (← latexPP h).protect 80

end DocsLatex
