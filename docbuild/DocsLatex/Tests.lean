import DocsLatex.Export

/-!
# Tests for the LaTeX notation

The docs show this LaTeX in place of the Lean statements, so what it says has to be right:
argument orders, parentheses, and falling back when a constant has no rule.
-/

open Lean Meta Elab DocsLatex
open MathPhysicsTheory.SturmLiouville MathPhysicsTheory

/-- `#tex vars => e` prints `e` as in the docs, or the constants without a rule. -/
elab "#tex " bs:bracketedBinder* " => " e:term : command =>
  Command.runTermElabM fun _ => Term.elabBinders bs fun _ => do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize e none)
    let (tex, st) ← ((tex e).run { familySubscripts := false, implicationAssoc := true }).run {}
    if st.unsupported.isEmpty then logInfo tex
    else logInfo m!"no rule: {st.unsupported.toList}"

/-! Sets -/
/-- info: x \in [a, b] -/
#guard_msgs in #tex (x a b : ℝ) => x ∈ Set.Icc a b
/-- info: x \notin s -/
#guard_msgs in #tex (x : ℝ) (s : Set ℝ) => x ∉ s
/-- info: s \subseteq t -/
#guard_msgs in #tex (s t : Set ℝ) => s ⊆ t
/-- info: \{x \in (a, b) \mid f(x) = 0\} -/
#guard_msgs in #tex (a b : ℝ) (f : ℝ → ℝ) => {x | x ∈ Set.Ioo a b ∧ f x = 0}

/-! Quantifiers: bounds, grouping and scope -/
/-- info: \forall\, x \in s,\ 0 < x -/
#guard_msgs in #tex (s : Set ℝ) => ∀ x ∈ s, 0 < x
/-- info: \exists\, x \in s,\ 0 < x -/
#guard_msgs in #tex (s : Set ℝ) => ∃ x ∈ s, 0 < x
/-- info: \forall\, x, y \in \mathbb{R},\ x < y -/
#guard_msgs in #tex => ∀ x y : ℝ, x < y
/-- info: (\forall\, x \in \mathbb{R},\ 0 < x) \ \text{and}\  p -/
#guard_msgs in #tex (p : Prop) => (∀ x : ℝ, 0 < x) ∧ p
/-- info: (p \implies q) \implies r -/
#guard_msgs in #tex (p q r : Prop) => (p → q) → r

/-! Arithmetic -/
/-- info: a - (b - c) -/
#guard_msgs in #tex (a b c : ℝ) => a - (b - c)
/-- info: (a + b) \cdot c -/
#guard_msgs in #tex (a b c : ℝ) => (a + b) * c
/-- info: (\sin a)^{2} -/
#guard_msgs in #tex (a : ℝ) => Real.sin a ^ 2

/-! Sequences and names -/
/-- info: X_{k}(x) -/
#guard_msgs in #tex (Xₙ : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) => Xₙ k x
/-- info: \{X_{n}\}_{n \in \mathbb{N}} -/
#guard_msgs in #tex (Xₙ : ℕ → ℝ → ℝ) => Xₙ
/-- info: X_{n}(x) -/
#guard_msgs in #tex (Xₙ : ℝ → ℝ) (x : ℝ) => Xₙ x
/-- info: u_{1}(k) -/
#guard_msgs in #tex (u₁ : ℕ → ℝ) (k : ℕ) => u₁ k

/-! Calculus -/
/-- info: \mathop{\displaystyle\int\limits_{a}^{b}} f(x) \cdot g(x)\,dx -/
#guard_msgs in #tex (f g : ℝ → ℝ) (a b : ℝ) => ∫ x in a..b, f x * g x
/-- info: \left(\mathop{\displaystyle\int\limits_{a}^{b}} (f(x) + g(x))\,dx\right) \cdot c -/
#guard_msgs in #tex (f g : ℝ → ℝ) (a b c : ℝ) => (∫ x in a..b, f x + g x) * c
/-- info: f''(x) -/
#guard_msgs in #tex (f : ℝ → ℝ) (x : ℝ) => deriv (deriv f) x
/-- info: (f|_{s})'(x) -/
#guard_msgs in #tex (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) => derivWithin f s x
/-- info: f\text{ has derivative }d\text{ at }x\text{ within }s -/
#guard_msgs in #tex (f : ℝ → ℝ) (d x : ℝ) (s : Set ℝ) => HasDerivWithinAt f d s x
/-- info: f \in C^{2}(s) -/
#guard_msgs in #tex (f : ℝ → ℝ) (s : Set ℝ) => ContDiffOn ℝ 2 f s
/-- info: f\text{ is differentiable at }x\text{ within }s -/
#guard_msgs in #tex (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) => DifferentiableWithinAt ℝ f s x
/-- info: \sum_{n=0}^{N - 1} f(n) -/
#guard_msgs in #tex (f : ℕ → ℝ) (N : ℕ) => ∑ n ∈ Finset.range N, f n
/-- info: f(x) \to b\text{ as }x \to a,\ x \in s -/
#guard_msgs in #tex (f : ℝ → ℝ) (a b : ℝ) (s : Set ℝ) =>
  Filter.Tendsto f (nhdsWithin a s) (nhds b)

/-! This library -/
/-- info: w_{P}(x) \cdot p_{P}(x) -/
#guard_msgs in #tex (P : Problem) (x : ℝ) => P.w x * P.L.p x
/-- info: X_{I,k}(x) -/
#guard_msgs in #tex (I : InverseProblem) (k : ℕ) (x : ℝ) => I.Xₙ k x
/-- info: (\href{decl:MathPhysicsTheory.SturmLiouville.Operator.apply}{L}\,y)(x) -/
#guard_msgs in #tex (L : SturmLiouville.Operator) (y : ℝ → ℝ) (x : ℝ) => L.apply y x
/--
info: \href{decl:MathPhysicsTheory.SturmLiouville.Eigenvalues.eigenvalues}{\lambda_{n}}(P)
-/
#guard_msgs in #tex (P : Problem) (n : ℕ) => Eigenvalues.eigenvalues P n

/-! No rule: reported, however deep it is -/
/-- info: no rule: [Nat.gcd] -/
#guard_msgs in #tex (a b c : ℕ) => ∀ x : ℕ, x + Nat.gcd a b = c

/-! Long quantified statements get a line for each condition -/
/-- `#layout vars => p` prints the lines of `p` as in the docs. -/
elab "#layout " bs:bracketedBinder* " => " e:term : command =>
  Command.runTermElabM fun _ => Term.elabBinders bs fun _ => do
    let e ← instantiateMVars (← Term.elabTermAndSynthesize e none)
    match ← supported (propTex e) with
    | .ok tex => logInfo tex
    | .error missing => logInfo m!"no rule: {missing.toList}"

/-- info: \exists\, x \in \mathbb{R},\ 0 < x \ \text{and}\  x < a -/
#guard_msgs in #layout (a : ℝ) => ∃ x : ℝ, 0 < x ∧ x < a
/--
info: \exists\, x \in \mathbb{R},
\quad (\forall\, y \in \mathbb{R},\ f(x) < f(y) \ \text{and}\  g(x) < g(y))\quad\text{and}
\quad (f(x) = 0 \ \text{or}\  g(x) = 0)\quad\text{and}
\quad f(x) + g(x) + a < f(a) + g(a) + x
-/
#guard_msgs in #layout (a : ℝ) (f g : ℝ → ℝ) => ∃ x : ℝ, (∀ y, f x < f y ∧ g x < g y) ∧
  (f x = 0 ∨ g x = 0) ∧ f x + g x + a < f a + g a + x
