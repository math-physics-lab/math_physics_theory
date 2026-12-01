module

public import Mathlib

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Robin boundary conditions

The Robin boundary operator at a point `c` with coefficients `α` and `β` acts on a function `y`
by `B y = α y(c) + β y'(c)`. A Robin boundary condition prescribes the value of `B y`:
`α y(c) + β y'(c) = g(c)` for a given function `g`. It is homogeneous when `g = 0`, as in a
Sturm-Liouville problem.

`β = 0` gives the Dirichlet operator `y(c)`, and `α = 0` the Neumann operator `y'(c)`.

The derivative `y'(c)` is taken within a set `s`, the domain of `y`, and uses only the values of
`y` on `s`. For a boundary condition at an endpoint `c` of `s = [a, b]` it is the one-sided
derivative, as for a function defined on `[a, b]`; with `s = univ` it is the usual derivative
(`apply_univ`).

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.1
  "Sturm-Liouville Operators".
-/

@[expose] public section

namespace MathPhysicsTheory.BoundaryConditions.Robin

/-- A Robin boundary operator: the point `c` and the coefficients `α` and `β` of
`B y = α y(c) + β y'(c)`. -/
structure Operator where
  /-- The coefficient of `y(c)`. -/
  α : ℝ
  /-- The coefficient of `y'(c)`. -/
  β : ℝ
  /-- The point the condition is imposed at. -/
  c : ℝ

namespace Operator

/-- The Robin boundary operator `B y = α y(c) + β y'(c)`, with the derivative taken within `s`. -/
noncomputable def apply (B : Operator) (s : Set (ℝ)) (y : ℝ → ℝ) : ℝ :=
  B.α * y (B.c) + B.β * derivWithin (y) (s) (B.c)

/-- With `s = univ` the derivative is the usual one: `B y = α y(c) + β y'(c)`. -/
theorem apply_univ (B : Operator) (y : ℝ → ℝ) :
    B.apply (Set.univ) (y) = B.α * y (B.c) + B.β * deriv (y) (B.c) := by
  simp [apply, derivWithin_univ]

/-- The Robin operator is additive on functions differentiable within `s` at `c`. -/
theorem apply_add (B : Operator) {s : Set (ℝ)} {y z : ℝ → ℝ}
    (hy : DifferentiableWithinAt (ℝ) (y) (s) (B.c))
    (hz : DifferentiableWithinAt (ℝ) (z) (s) (B.c)) :
    B.apply (s) (fun x => y (x) + z (x)) = B.apply (s) (y) + B.apply (s) (z) := by
  simp only [apply, derivWithin_fun_add (hy) (hz)]
  ring

/-- The Robin operator commutes with scalar multiplication. -/
theorem apply_const_mul (B : Operator) (s : Set (ℝ)) (k : ℝ) (y : ℝ → ℝ) :
    B.apply (s) (fun x => k * y (x)) = k * B.apply (s) (y) := by
  simp only [apply, derivWithin_const_mul_field]
  ring

/-- `y` satisfies the Robin boundary condition with right-hand side `g`:
`α y(c) + β y'(c) = g(c)`, with the derivative taken within `s`. -/
def Satisfies (B : Operator) (s : Set (ℝ)) (g : ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  B.apply (s) (y) = g (B.c)

/-- If `y` and `z` satisfy Robin conditions with right-hand sides `g₁` and `g₂`, then `y + z`
satisfies the one with right-hand side `g₁ + g₂`. -/
theorem satisfies_add (B : Operator) {s : Set (ℝ)} {g₁ g₂ : ℝ → ℝ} {y z : ℝ → ℝ}
    (hy : DifferentiableWithinAt (ℝ) (y) (s) (B.c))
    (hz : DifferentiableWithinAt (ℝ) (z) (s) (B.c))
    (h₁ : B.Satisfies (s) (g₁) (y)) (h₂ : B.Satisfies (s) (g₂) (z)) :
    B.Satisfies (s) (fun x => g₁ (x) + g₂ (x)) (fun x => y (x) + z (x)) := by
  unfold Satisfies at h₁ h₂ ⊢
  rw [B.apply_add (hy) (hz), h₁, h₂]

/-- If `y` satisfies the Robin condition with right-hand side `g`, then `k y` satisfies the one
with right-hand side `k g`. -/
theorem satisfies_const_mul (B : Operator) {s : Set (ℝ)} {g : ℝ → ℝ} {y : ℝ → ℝ} (k : ℝ)
    (h : B.Satisfies (s) (g) (y)) :
    B.Satisfies (s) (fun x => k * g (x)) (fun x => k * y (x)) := by
  unfold Satisfies at h ⊢
  rw [apply_const_mul, h]

end Operator

end MathPhysicsTheory.BoundaryConditions.Robin

end
