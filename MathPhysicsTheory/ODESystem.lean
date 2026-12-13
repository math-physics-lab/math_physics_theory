module

public import Mathlib

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Systems of ordinary differential equations
-/

@[expose] public section

namespace MathPhysicsTheory

/-- The assumptions on the left-hand sides `F` of a system of `m` ordinary differential equations
in unknown functions of orders `n`. -/
structure ODESystem.Assumptions (m : ℕ) (n : Fin (m) → ℕ)
    (F : Fin (m) → ℂ × ((j : Fin (m)) → Fin (n (j) + 1) → ℂ) → ℂ) : Prop where
  /-- Each `Fᵢ` is analytic everywhere. -/
  analytic_F : ∀ i, AnalyticOnNhd (ℂ) (F (i)) (Set.univ)

/-- A system of `m` ordinary differential equations
`Fᵢ(t, y₁, y₁', …, y₁⁽ⁿ¹⁾, …, yₘ, yₘ', …, yₘ⁽ⁿᵐ⁾) = 0` in `m` unknown functions `y₁, …, yₘ`
of `t`, where `yⱼ` has order `nⱼ`, satisfying the `Assumptions`. The argument `(t, Y)` of `Fᵢ`
stands for `t` and the derivatives `Y j k = yⱼ⁽ᵏ⁾`, `k ≤ nⱼ`. -/
structure ODESystem where
  /-- The number of equations, equal to the number of unknown functions `y₁, …, yₘ`. -/
  m : ℕ
  /-- The orders: `n j` is the highest derivative of `yⱼ` that appears in the equations. -/
  n : Fin (m) → ℕ
  /-- The left-hand sides: `F i` is `Fᵢ`. Its argument is a pair `(t, Y)`, where `t : ℂ` and
  `Y j k : ℂ` stands for the `k`-th derivative `yⱼ⁽ᵏ⁾`, `k = 0, …, n j`. The value is a complex
  number, and the `i`-th equation is `F i (t, Y) = 0`. -/
  F : Fin (m) → ℂ × ((j : Fin (m)) → Fin (n (j) + 1) → ℂ) → ℂ
  /-- The assumptions on `F`: every `Fᵢ` is analytic everywhere. -/
  assumptions : ODESystem.Assumptions (m) (n) (F)

namespace ODESystem

/-- `y = (y₁, …, yₘ)` solves the system: every `yⱼ` is complex differentiable on `ℂ` and
`Fᵢ(t, Y) = 0` for every `i` and every `t ∈ ℂ`, where `Y j k = yⱼ⁽ᵏ⁾(t)`. -/
def IsSolution (S : ODESystem) (y : Fin (S.m) → ℂ → ℂ) : Prop :=
  (∀ j, Differentiable (ℂ) (y (j))) ∧
    ∀ t i, S.F (i) (t, fun j (k : Fin (S.n (j) + 1)) => iteratedDeriv (k) (y (j)) (t)) = 0

end ODESystem

end MathPhysicsTheory

end
