import MathPhysicsTheory

/-! Tests for `MathPhysicsTheory.BoundaryConditions.Neumann`. -/

open MathPhysicsTheory.BoundaryConditions
open MathPhysicsTheory.BoundaryConditions.Neumann

/-- The Neumann operator is the derivative: `exp'(0) = 1`. -/
example : ({ c := 0 : Operator }).apply (Set.univ) (Real.exp) = 1 := by
  simp [derivWithin_univ]

/-- It agrees with the Robin operator with `α = 0`, `β = 1`. -/
example (s : Set (ℝ)) (c : ℝ) (y : ℝ → ℝ) :
    ({ c := c : Operator }).apply (s) (y) =
      ({ α := 0, β := 1, c := c : Robin.Operator }).apply (s) (y) :=
  rfl

/-- `cos` satisfies the homogeneous Neumann condition `y'(π) = 0`. -/
example : ({ c := Real.pi : Operator }).Satisfies (Set.univ) (0) (Real.cos) := by
  simp [Operator.satisfies_iff, derivWithin_univ]

/-- `sin` does not satisfy `y'(0) = 0`. -/
example : ¬ ({ c := 0 : Operator }).Satisfies (Set.univ) (0) (Real.sin) := by
  simp [Operator.satisfies_iff, derivWithin_univ]

/-- `sin + cos` satisfies `y'(0) = 1 + 0`. -/
example : ({ c := 0 : Operator }).Satisfies (Set.univ) (fun _ => 1 + 0)
    (fun x => Real.sin (x) + Real.cos (x)) :=
  Operator.satisfies_add (_) ((Real.differentiable_sin (_)).differentiableWithinAt)
    ((Real.differentiable_cos (_)).differentiableWithinAt)
    (by simp [Operator.satisfies_iff, derivWithin_univ])
    (by simp [Operator.satisfies_iff, derivWithin_univ])

/-- The Neumann condition at the endpoint `π` of `[0, π]` uses the one-sided derivative:
`cos'(π⁻) = -sin(π) = 0`. -/
example : ({ c := Real.pi : Operator }).Satisfies (Set.Icc (0) (Real.pi)) (0) (Real.cos) := by
  rw [Operator.satisfies_iff,
    Real.differentiable_cos.differentiableAt.derivWithin
      (uniqueDiffOn_Icc (Real.pi_pos) (_) (by simp [Real.pi_pos.le]))]
  simp
