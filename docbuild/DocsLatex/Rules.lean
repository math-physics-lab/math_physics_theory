import LeanTeX.Mathlib

/-!
# LaTeX notation for Lean core and Mathlib

Rules for the constants the docs use, on top of (and in places replacing) LeanTeX's own. The last
rule for a constant wins. A constant without a rule is recorded in `State.unsupported`, and the
docs then show the declaration as Lean code rather than a half-translated formula.

Take care with argument orders: a wrong rule misstates theorems. `DocsLatex/Tests.lean` pins the
output.
-/

open Lean Meta LeanTeX
open scoped MkAppNMacro

namespace DocsLatex

/-! ### Names -/

/-- Unicode subscripts, as text. -/
def subscript? : Char → Option Char
  | '₀' => '0' | '₁' => '1' | '₂' => '2' | '₃' => '3' | '₄' => '4'
  | '₅' => '5' | '₆' => '6' | '₇' => '7' | '₈' => '8' | '₉' => '9'
  | 'ₐ' => 'a' | 'ᵢ' => 'i' | 'ⱼ' => 'j' | 'ₙ' => 'n' | 'ₘ' => 'm'
  | _ => none

/-- Splits `Xₙ` into `X` and `n`. -/
def splitSubscript (s : String) : String × String :=
  let cs := s.toList.reverse
  let sub := cs.takeWhile fun c => (subscript? c).isSome
  (String.ofList (cs.drop sub.length).reverse, String.ofList (sub.reverse.filterMap subscript?))

def charTex : Char → String
  | 'ℓ' => "\\ell "
  | '_' => "\\_"
  | c => let s := c.toLatex; if s.startsWith "\\" then s ++ " " else s

/-- A name as a symbol: one letter as is, several letters upright (they aren't a product). -/
def baseTex (s : String) : String :=
  let letters := s.toList.filter (· != '\'')
  let tex := String.join (letters.map charTex)
  let primes := String.ofList (s.toList.filter (· == '\''))
  let tex := if letters.length > 1 then "\\mathrm{" ++ tex ++ "}" else tex.trimAscii.toString
  tex ++ primes

/-- The symbol for `name` with further subscripts, after the one in the name itself. -/
def symbol (name : String) (subs : List String := []) : LatexData :=
  let (base, sub) := splitSubscript name
  let subs := if sub.isEmpty then subs else sub :: subs
  let tex := baseTex base
  .atomString (if subs.isEmpty then tex else tex ++ "_{" ++ ",".intercalate subs ++ "}")

def nameString (n : Name) : String := n.simpMacroScopes.toString (escape := false)

def nameTex (n : Name) : String := (symbol (nameString n)).latex.1

/-- The LaTeX for `e`, as a string. -/
def tex (e : Expr) : LatexPrinterM String := return (← latexPP e).latex.1

def markUnsupported (n : Name) : LatexPrinterM Unit :=
  modify fun st => { st with unsupported := st.unsupported.insert n }

/-- Applies `f` to arguments that are already printed. -/
def applyTo (f : LatexData) (args : Array LatexData) : LatexData :=
  if args.isEmpty then f else
    f.protectRight funAppBP ++ (LatexData.intercalate ", " args).parens
      |>.mergeBP (lbp := .NonAssoc funAppBP) (rbp := .NonAssoc funAppBP)

/-- Whether `name : type` is a sequence written with its index, like `Xₙ : ℕ → …`. -/
def isSequence (name : String) (type : Expr) : MetaM Bool := do
  let sub := (splitSubscript name).2
  if sub.isEmpty || sub.any (·.isDigit) then return false
  let type ← whnfR type
  return type.isForall && type.bindingDomain!.isConstOf ``Nat

/-- The symbol for `name : type` applied to `args`. For a sequence `Xₙ`, the first argument
replaces the index, `X_k(x)`, and the sequence itself is `{X_n}_{n ∈ ℕ}`. -/
def symbolApp (name : String) (type : Expr) (subs : List String) (args : Array Expr) :
    LatexPrinterM LatexData := do
  if ← isSequence name type then
    let (base, index) := splitSubscript name
    if h : 0 < args.size then
      return applyTo (symbol base (subs ++ [← tex args[0]])) (← (args.extract 1 args.size).mapM latexPP)
    return .atomString ("\\{" ++ (symbol base (subs ++ [index])).latex.1 ++ "\\}_{" ++ index ++ " \\in \\mathbb{N}}")
  return applyTo (symbol name subs) (← args.mapM latexPP)

latex_pp_rules (kind := fvar)
  | .fvar i => do
    let decl ← i.getDecl
    symbolApp (nameString decl.userName) decl.type [] #[]
latex_pp_rules (kind := app) | e => do
  let .fvar i := e.getAppFn | failure
  let decl ← i.getDecl
  symbolApp (nameString decl.userName) decl.type [] e.getAppArgs

/-- Constants without a rule. -/
latex_pp_rules (kind := const)
  | .const c _ => do
    markUnsupported c
    return .atomString ("\\operatorname{" ++ (nameString c).replace "_" "\\_" ++ "}")

/-! ### Binders and logic -/

/-- What `names` range over: `x, y \in \mathbb{R}`, `f : A \to B`, `s \subseteq A`. -/
def typing (names : Array String) (type : Expr) : LatexPrinterM LatexData := do
  let ns := ", ".intercalate names.toList
  let sep ← do
    if type.isForall || type.isSort then pure " : "
    else if type.isAppOfArity ``Set 1 then
      return .ofString (ns ++ " \\subseteq " ++ (← tex type.appArg!))
    else
      -- Structures of the library are kinds of objects, not sets.
      match type.getAppFn.constName? with
      | some c => pure (if isStructure (← getEnv) c && c.getRoot == `MathPhysicsTheory
          then " : " else " \\in ")
      | none => pure " \\in "
  return .ofString (ns ++ sep ++ (← tex type))

/-- `x ∈ s` for the variable `x`: gives `s`. -/
def memOf? (x : Expr) (p : Expr) : Option Expr :=
  match p with
  | mkAppN (.const ``Membership.mem _) #[_, _, _, s, y] =>
    if y == x && !s.containsFVar x.fvarId! then some s else none
  | _ => none

/-- `q dom, body`. TeX ignores the space after `\exists`, so `\,` adds a visible one. -/
def quantifier (q : String) (dom : LatexData) (body : LatexData) : LatexData :=
  (q ++ "\\, " ++ dom ++ ",\\ " ++ body).resetBP (.Infinity) (.NonAssoc 0)

/-- Takes `∀ x, p` apart, with `∀ x ∈ s` for bounded quantifiers and equal types grouped: gives `k`
the LaTeX of `x ∈ s` and the expression `p`. -/
partial def forallParts (e : Expr) (k : LatexData → Expr → LatexPrinterM α)
    (names : Array String := #[]) : LatexPrinterM α := do
  withBindingBodyUnusedName e fun name body => do
    let names := names.push (nameTex name)
    let x := (← getLCtx).lastDecl.get!.toExpr
    let type := e.bindingDomain!
    if body.isArrow then
      if let some s := memOf? x body.bindingDomain! then
        if names.size == 1 then
          let dom : LatexData := .ofString (names[0]! ++ " \\in " ++ (← tex s))
          return ← k dom body.bindingBody!
    if body.isForall && !body.isArrow && body.bindingDomain! == type then
      unless ← nextIsBounded body do return ← forallParts body k names
    k (← typing names type) body
where
  /-- Whether `e = ∀ y, y ∈ s → …`, which has its own form. -/
  nextIsBounded (e : Expr) : LatexPrinterM Bool :=
    withBindingBodyUnusedName e fun _ body => do
      let y := (← getLCtx).lastDecl.get!.toExpr
      return body.isArrow && (memOf? y body.bindingDomain!).isSome

/-- Whether `e` is `∀ x, p`, and not an implication or a type. -/
def isQuantifiedForall (e : Expr) : MetaM Bool := do
  unless e.isForall do return false
  unless ← isProp e do return false
  return !(e.isArrow && (← isProp e.bindingDomain!))

def forallTex (e : Expr) : LatexPrinterM LatexData :=
  forallParts e fun dom body => return quantifier "\\forall" dom (← latexPP body)

latex_pp_rules (kind := forallE) | e => do
  unless ← isQuantifiedForall e do failure
  -- A proof the body depends on, or an instance: not something to quantify over in a formula.
  if ← isProp e.bindingDomain! then markUnsupported `proofBinder
  if e.bindingInfo!.isInstImplicit then markUnsupported `instBinder
  forallTex e

/-- `forallParts` for `∃ x, p x`. -/
partial def existsParts (p : Expr) (k : LatexData → Expr → LatexPrinterM α)
    (names : Array String := #[]) : LatexPrinterM α := do
  withBindingBodyUnusedName' p `x fun name body => do
    let names := names.push (nameTex name)
    let x := (← getLCtx).lastDecl.get!.toExpr
    let type ← inferType x
    if ← isProp type then markUnsupported `proofBinder
    if names.size == 1 then
      if let mkAppN (.const ``And _) #[m, rest] := body then
        if let some s := memOf? x m then
          return ← k (.ofString (names[0]! ++ " \\in " ++ (← tex s))) rest
    if let mkAppN (.const ``Exists _) #[type', .lam n d b bi] := body then
      if type' == type && !(memBody (.lam n d b bi)) then
        return ← existsParts (.lam n d b bi) k names
    k (← typing names type) body
where
  memBody : Expr → Bool
    | .lam _ _ (mkAppN (.const ``And _) #[mkAppN (.const ``Membership.mem _) #[_, _, _, _, .bvar 0], _]) _ => true
    | _ => false

latex_pp_app_rules (const := Exists)
  | _, #[_, p] => existsParts p fun dom body => return quantifier "\\exists" dom (← latexPP body)

def_latex_binop And " \\ \\text{and}\\  " 35 .right
def_latex_binop Or " \\ \\text{or}\\  " 30 .right
def_latex_binop Iff " \\iff " 20 .none

/-- `x ↦ e`, or `(x, y) ↦ e` for nested functions. -/
partial def lambdaTex (e : Expr) (names : Array String := #[]) : LatexPrinterM LatexData := do
  if e.isLambda then
    withBindingBodyUnusedName e fun name body => lambdaTex body (names.push (nameTex name))
  else
    let args := ", ".intercalate names.toList
    let args := if names.size == 1 then args else "(" ++ args ++ ")"
    return .ofString args ++ LatexData.nonAssocOp " \\mapsto " 0 ++ (← latexPP e)

latex_pp_rules (kind := lam) | e => lambdaTex e

latex_pp_app_rules (const := ite)
  | _, #[_, c, _, a, b] => do
    return .atomString ("\\begin{cases}" ++ (← tex a) ++ " & \\text{if } " ++ (← tex c) ++ " \\\\ " ++
      (← tex b) ++ " & \\text{otherwise}\\end{cases}")

/-! ### Coercions -/

latex_pp_app_rules (const := Subtype.val)
  | _, #[_, _, x] => latexPP x
latex_pp_app_rules (const := Fin.val)
  | _, #[_, x] => latexPP x
latex_pp_app_rules (const := Set.Elem)
  | _, #[_, s] => latexPP s
latex_pp_app_rules (const := DFunLike.coe)
  | _, #[_, _, _, _, f] => latexPP f

/-! ### Numbers, sets and functions -/

latex_pp_const_rule Complex := return .atomString "\\mathbb{C}"

latex_pp_app_rules (const := Real.exp)
  | _, #[x] => return .atomString "\\exp" ++ (← latexPP x).parens
latex_pp_trig_rule Real.arctan "\\arctan"

/-- `ℕ_{<n}` for `Fin n`. -/
latex_pp_app_rules (const := Fin)
  | _, #[n] => return .atomString ("\\mathbb{N}_{<" ++ (← tex n) ++ "}")

latex_pp_app_rules (const := abs)
  | _, #[_, _, _, x] => return .atomString ("\\left|" ++ (← tex x) ++ "\\right|")
latex_pp_app_rules (const := Norm.norm)
  | _, #[_, _, x] => return .atomString ("\\left\\|" ++ (← tex x) ++ "\\right\\|")
latex_pp_app_rules (const := Inner.inner)
  | _, #[_, _, _, x, y] =>
    return .atomString ("\\left\\langle " ++ (← tex x) ++ ", " ++ (← tex y) ++ "\\right\\rangle")

latex_pp_app_rules (const := Set)
  | _, #[a] => return .atomString "\\mathcal{P}" ++ (← latexPP a).parens
latex_pp_app_rules (const := Set.univ)
  | _, #[a] => latexPP a
latex_pp_app_rules (const := Set.ofPred)
  | _, #[_, p] => withBindingBodyUnusedName' p `x fun name body => do
    let x := (← getLCtx).lastDecl.get!.toExpr
    if let mkAppN (.const ``And _) #[m, rest] := body then
      if let some s := memOf? x m then
        return .atomString ("\\{" ++ nameTex name ++ " \\in " ++ (← tex s) ++ " \\mid " ++ (← tex rest) ++ "\\}")
    return .atomString ("\\{" ++ (← typing #[nameTex name] (← inferType x)).latex.1 ++ " \\mid " ++
      (← tex body) ++ "\\}")
latex_pp_app_rules (const := Set.range)
  | _, #[_, _, f] => withBindingBodyUnusedName' f `n fun name body => do
    let x := (← getLCtx).lastDecl.get!.toExpr
    return .atomString ("\\{" ++ (← tex body.headBeta) ++ " \\mid " ++
      (← typing #[nameTex name] (← inferType x)).latex.1 ++ "\\}")
latex_pp_app_rules (const := Set.encard)
  | _, #[_, s] => return .atomString "\\#" ++ (← latexPP s).toAtom
latex_pp_app_rules (const := SProd.sprod)
  | _, #[_, _, _, _, s, t] =>
    return (← latexPP s).protectRight 71 ++ LatexData.nonAssocOp " \\times " 71 ++ (← latexPP t).protectLeft 71
latex_pp_app_rules (const := closure)
  | _, #[_, _, s] => return .atomString ("\\overline{" ++ (← tex s) ++ "}")

/-- On sets, `≤` is inclusion (Mathlib's `⊆` unfolds to it). -/
latex_pp_app_rules (const := LE.le)
  | _, #[.app (.const ``Set _) _, _, s, t] =>
    return (← latexPP s).protectRight 50 ++ LatexData.nonAssocOp " \\subseteq " 50 ++ (← latexPP t).protectLeft 50
latex_pp_app_rules (const := LT.lt)
  | _, #[.app (.const ``Set _) _, _, s, t] =>
    return (← latexPP s).protectRight 50 ++ LatexData.nonAssocOp " \\subset " 50 ++ (← latexPP t).protectLeft 50

latex_pp_app_rules (const := Prod.fst)
  | _, #[_, _, z] => return (← latexPP z).toAtom.sub (.atomString "1")
latex_pp_app_rules (const := Prod.snd)
  | _, #[_, _, z] => return (← latexPP z).toAtom.sub (.atomString "2")

latex_pp_app_rules (const := HSMul.hSMul)
  | _, #[_, _, _, _, c, v] =>
    return (← latexPP c).protectRight 70 ++ LatexData.leftAssocOp " \\cdot " 70 ++ (← latexPP v).protectLeft 70

/-! ### Matrices -/

/-- The entries of `![a, b, c]`. -/
partial def vecEntries? : Expr → Option (List Expr)
  | mkAppN (.const ``Matrix.vecCons _) #[_, _, a, v] => (a :: ·) <$> vecEntries? v
  | mkAppN (.const ``Matrix.vecEmpty _) #[_] => some []
  | _ => none

latex_pp_app_rules (const := Matrix.vecCons)
  | f, args => do
    let some entries := vecEntries? (mkAppN f args) | failure
    return (LatexData.intercalate ",\\ " (← entries.toArray.mapM latexPP)).parens
/-- A matrix by its rows, `(row_i)_i`. -/
latex_pp_rules (kind := app)
  | mkAppN (.const ``DFunLike.coe _) #[_, _, _, _, mkAppN (.const ``Matrix.of _) #[_, _, _], .lam n t b bi] =>
    withBindingBodyUnusedName (.lam n t b bi) fun name body =>
      return .atomString ("\\left(" ++ (← tex body) ++ "\\right)_{" ++
        (← typing #[nameTex name] t).latex.1 ++ "}")
latex_pp_app_rules (const := Matrix)
  | _, #[mkAppN (.const ``Fin _) #[m], mkAppN (.const ``Fin _) #[n], a] =>
    return (← latexPP a).toAtom.sup ((← latexPP m).protect 71 ++ " \\times " ++ (← latexPP n).protect 71)
latex_pp_app_rules (const := Matrix.det)
  | _, #[_, _, _, _, _, A] => return .atomString "\\det" ++ (← latexPP A).parens
latex_pp_app_rules (const := Matrix.mulVec)
  | _, #[_, _, _, _, _, A, v] =>
    return (← latexPP A).protect 80 ++ LatexData.nonAssocOp " \\, " 80 ++ (← latexPP v).protect 80
latex_pp_app_rules (const := Matrix.cramer)
  | _, #[_, _, _, _, _, A] => return .atomString "\\operatorname{cramer}" ++ (← latexPP A).parens

/-- Sums over `Finset.range (N)`: `∑_{n=0}^{N-1}`. -/
latex_pp_app_rules (const := Finset.sum)
  | _, #[_, _, _, mkAppN (.const ``Finset.range _) #[N], f] => do
    let hi ← latexPP N
    let hi := (hi.protectRight 65 ++ LatexData.ofString " - 1").latex.1
    withBindingBodyUnusedName' f `i fun name body => do
      let sum := LatexData.atomString ("\\sum_{" ++ nameTex name ++ "=0}^{" ++ hi ++ "} ") |>.bigger 1
      return (sum ++ (← latexPP body).protectLeft 66).resetBP .Infinity (.NonAssoc 65)

/-! ### Calculus -/

/-- Integrals end with `dx`, so they only need parentheses inside products. `\displaystyle` keeps the
sign full size in fractions and running text; `\mathop` limits it to the sign. -/
def integralTex (sign : String) (f : Expr) (measure : String → LatexPrinterM String) :
    LatexPrinterM LatexData :=
  withBindingBodyUnusedName' f `x fun name body => do
    let body := ((← latexPP body.headBeta).protect 65).latex.1
    let d ← measure (nameTex name)
    return (LatexData.atomString ("\\mathop{\\displaystyle" ++ sign ++ "} " ++ body ++ "\\," ++ d)).bigger 1
      |>.resetBP .Infinity (.NonAssoc 70)

latex_pp_app_rules (const := intervalIntegral)
  | _, #[_, _, _, f, a, b, mkAppN (.const ``MeasureTheory.MeasureSpace.volume _) #[_, _]] => do
    integralTex ("\\int\\limits_{" ++ (← tex a) ++ "}^{" ++ (← tex b) ++ "}") f fun x => return "d" ++ x
latex_pp_app_rules (const := MeasureTheory.integral)
  | _, #[_, _, _, _, _, μ, f] =>
    integralTex "\\int" f fun x => return "d" ++ (← tex μ) ++ "(" ++ x ++ ")"

/-- The derivative of `f` at `x`, within `s` if given. `mark` is `|_{s}`. -/
def derivTex (f : Expr) (x? : Option Expr) (s? : Option Expr) : LatexPrinterM LatexData := do
  let within ← s?.mapM tex
  if f.isLambda then
    let some x := x? | failure
    let op (v : String) := match within with
      | some w => "\\left(\\frac{d}{d" ++ v ++ "}\\right)_{\\!" ++ w ++ "}"
      | none => "\\frac{d}{d" ++ v ++ "}"
    -- At a variable the body doesn't mention, name the bound variable after it.
    if x.isFVar && !f.containsFVar x.fvarId! then
      let v ← tex x
      let body ← latexPP (f.beta #[x])
      return (LatexData.atomString (op v) ++ body.brackets).bigger 1 |>.resetBP .Infinity .Infinity
    withBindingBodyUnusedName f fun name body => do
      let v := nameTex name
      let body ← latexPP body
      return LatexData.atomString (op v) ++ body.brackets ++ "\\Big|_{" ++ v ++ "=" ++ (← tex x) ++ "}"
        |>.bigger 1 |>.resetBP .Infinity .Infinity
  else
    let f ← latexPP f
    let f' := match within with
      | some w => LatexData.atomString ("(" ++ f.toAtom.latex.1 ++ "|_{" ++ w ++ "})'")
      | none => LatexData.atomString ((f.protectRight funAppBP).latex.1 ++ "'")
    return applyTo f' (← x?.toArray.mapM latexPP)

latex_pp_app_rules (const := deriv)
  | _, #[_, _, _, _, _, _, f] => derivTex f none none
  | _, #[_, _, _, _, _, _, f, x] => derivTex f (some x) none
latex_pp_app_rules (const := derivWithin)
  | _, #[_, _, _, _, _, _, f, s, x] => derivTex f (some x) (some s)
latex_pp_app_rules (const := iteratedDeriv)
  | _, #[_, _, _, _, _, n, f, x] => do
    let f := (← latexPP f).protectRight funAppBP
    return applyTo (.atomString (f.latex.1 ++ "^{(" ++ (← tex n) ++ ")}")) #[← latexPP x]

/-- `f has derivative d at x`. Not `f'(x) = d`, which doesn't say that the derivative exists, and is
empty for `d = f'(x)`. -/
def hasDerivTex (f d x : Expr) (s? : Option Expr) : LatexPrinterM LatexData := do
  let within ← match s? with
    | some s => pure ("\\text{ within }" ++ (← tex s))
    | none => pure ""
  return (← latexPP f).protectRight 50 ++ LatexData.nonAssocOp "\\text{ has derivative }" 50 ++
    (← latexPP d).protectLeft 50 ++ "\\text{ at }" ++ (← latexPP x) ++ within

latex_pp_app_rules (const := HasDerivAt)
  | _, args => do
    let #[_, _, _, _, _, _, _, f, f', x] := args | failure
    hasDerivTex f f' x none
latex_pp_app_rules (const := HasDerivWithinAt)
  | _, args => do
    let #[_, _, _, _, _, _, _, f, f', s, x] := args | failure
    hasDerivTex f f' x (some s)

/-- A statement in words, `f is continuous`. -/
def predicate (subject : Expr) (words : String) : LatexPrinterM LatexData :=
  return (← latexPP subject).protectRight 50 ++ LatexData.nonAssocOp ("\\text{ " ++ words ++ "}") 50

def inSpace (f : Expr) (space : String) (s : Expr) : LatexPrinterM LatexData := do
  return (← latexPP f).protectRight 50 ++ LatexData.nonAssocOp " \\in " 50 ++
    LatexData.atomString space ++ (← latexPP s).parens

latex_pp_app_rules (const := Continuous)
  | _, #[_, _, _, _, f] => predicate f "is continuous"
latex_pp_app_rules (const := ContinuousOn)
  | _, #[_, _, _, _, f, s] => inSpace f "C" s
latex_pp_app_rules (const := ContinuousWithinAt)
  | _, #[_, _, _, _, f, s, x] => do
    return (← predicate f "is continuous at ") ++ (← latexPP x) ++ "\\text{ within }" ++ (← latexPP s)
latex_pp_app_rules (const := ContDiffOn)
  | _, args => do
    let #[_, _, _, _, _, _, _, _, n, f, s] := args | failure
    inSpace f ("C^{" ++ (← tex n) ++ "}") s

latex_pp_app_rules (const := Differentiable)
  | _, args => do
    let #[_, _, _, _, _, _, _, _, _, _, f] := args | failure
    predicate f "is differentiable"
latex_pp_app_rules (const := DifferentiableAt)
  | _, args => do
    let #[_, _, _, _, _, _, _, _, _, _, f, x] := args | failure
    return (← predicate f "is differentiable at ") ++ (← latexPP x)
latex_pp_app_rules (const := DifferentiableWithinAt)
  | _, args => do
    let #[_, _, _, _, _, _, _, _, _, _, f, s, x] := args | failure
    return (← predicate f "is differentiable at ") ++ (← latexPP x) ++ "\\text{ within }" ++
      (← latexPP s)
latex_pp_app_rules (const := AnalyticOnNhd)
  | _, args => do
    let #[_, _, _, _, _, _, _, _, f, s] := args | failure
    return (← predicate f "is analytic on ") ++ (← latexPP s)

latex_pp_app_rules (const := StrictMono)
  | _, #[_, _, _, _, f] => predicate f "is strictly increasing"
latex_pp_app_rules (const := Set.Finite)
  | _, #[_, s] => predicate s "is finite"
latex_pp_app_rules (const := Set.Infinite)
  | _, #[_, s] => predicate s "is infinite"
latex_pp_app_rules (const := Nonempty)
  | _, #[a] => predicate a "is nonempty"
latex_pp_app_rules (const := UniqueDiffOn)
  | _, args => do
    let some s := args.back? | failure
    unless args.size == 7 do failure
    predicate s "has unique derivatives"
latex_pp_app_rules (const := IsCompactOperator)
  | _, #[_, _, _, _, _, f] => predicate f "is compact"
latex_pp_app_rules (const := LinearMap.IsSymmetric)
  | _, #[_, _, _, _, _, T] => predicate T "is symmetric"
latex_pp_app_rules (const := ContinuousLinearMap.toLinearMap)
  | _, args => do
    unless args.size == 14 do failure
    latexPP args[13]!
latex_pp_app_rules (const := Submodule.orthogonal)
  | _, #[_, _, _, _, _, K] => return (← latexPP K).toAtom.sup (.atomString "\\perp")
latex_pp_app_rules (const := Submodule.span)
  | _, #[_, _, _, _, _, s] => return .atomString "\\operatorname{span}" ++ (← latexPP s).toAtom
latex_pp_app_rules (const := Summable)
  | _, #[_, _, _, _, f, mkAppN (.const ``SummationFilter.unconditional _) #[_]] =>
    withBindingBodyUnusedName' f `n fun name body => do
      return LatexData.atomString ("\\sum_{" ++ nameTex name ++ "} ") ++
        (← latexPP body.headBeta).protectLeft 66 ++ LatexData.nonAssocOp "\\text{ converges}" 50 |>.bigger 1

/-- `C_b(X, Y)` -/
latex_pp_app_rules (const := BoundedContinuousFunction)
  | _, #[a, b, _, _] =>
    return .atomString "C_b" ++ (LatexData.intercalate ", " #[← latexPP a, ← latexPP b]).parens

/-! ### Limits -/

/-- A name for the variable of a limit, if the function has none. -/
def limitVar (f : Expr) : MetaM Name := do
  let ty ← whnfR (← inferType f)
  return if ty.isForall && ty.bindingDomain!.isConstOf ``Nat then `n else `x

latex_pp_app_rules (const := Membership.mem)
  | _, #[_, _, _, mkAppN (.const ``nhds _) #[_, _, x], s] => do
    return (← predicate s "is a neighbourhood of ") ++ (← latexPP x)

/-- `x \to a`, for the filter `l` the variable `x` tends along. -/
def alongTex (x : String) (l : Expr) : LatexPrinterM String := do
  match l with
  | mkAppN (.const ``Filter.atTop _) #[_, _] => return x ++ " \\to \\infty"
  | mkAppN (.const ``nhds _) #[_, _, a] => return x ++ " \\to " ++ (← tex a)
  | mkAppN (.const ``nhdsWithin _) #[_, _, a, s] =>
    return x ++ " \\to " ++ (← tex a) ++ ",\\ " ++ x ++ " \\in " ++ (← tex s)
  | _ => markUnsupported ``Filter; failure

latex_pp_app_rules (const := Filter.Tendsto)
  | _, #[_, _, f, l, l'] => do
    let lim ← match l' with
      | mkAppN (.const ``Filter.atTop _) #[_, _] => pure (LatexData.atomString "\\infty")
      | mkAppN (.const ``nhds _) #[_, _, a] => latexPP a
      | _ => markUnsupported ``Filter; failure
    withBindingBodyUnusedName' f (← limitVar f) fun name body => do
      return (← latexPP body.headBeta).protectRight 50 ++ LatexData.nonAssocOp " \\to " 50 ++
        lim.protectLeft 50 ++ "\\text{ as }" ++ (← alongTex (nameTex name) l)
latex_pp_app_rules (const := Filter.limUnder)
  | _, args => do
    unless args.size == 6 do failure
    let #[l, f] := args.extract 4 6 | failure
    withBindingBodyUnusedName' f (← limitVar f) fun name body => do
      return (LatexData.atomString ("\\lim_{" ++ (← alongTex (nameTex name) l) ++ "} ")).bigger 1 ++
        (← latexPP body.headBeta).protectLeft 66 |>.resetBP .Infinity (.NonAssoc 65)
latex_pp_app_rules (const := TendstoUniformlyOn)
  | _, #[_, _, _, _, F, f, l, s] =>
    withBindingBodyUnusedName' F `n fun n body => do
      withBindingBodyUnusedName' body.headBeta `x fun x body => do
        let xe := (← getLCtx).lastDecl.get!.toExpr
        return (← latexPP body.headBeta).protectRight 50 ++ LatexData.nonAssocOp " \\to " 50 ++
          (← latexPP (f.beta #[xe])).protectLeft 50 ++ "\\text{ as }" ++ (← alongTex (nameTex n) l) ++
          "\\text{, uniformly in }" ++ nameTex x ++ " \\in " ++ (← latexPP s)

end DocsLatex
