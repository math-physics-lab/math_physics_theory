import MathPhysicsTheory

/-! Tests for `MathPhysicsTheory.BoundaryConditions.Robin`. -/

open MathPhysicsTheory.BoundaryConditions.Robin

/-- `2 exp(0) + 3 exp'(0) = 5`, with the usual derivative (`s = univ`). -/
example : ({ α := 2, β := 3, c := 0 : Operator }).apply (Set.univ) (Real.exp) = 5 := by
  norm_num [Operator.apply_univ]

/-- `exp` is annihilated by `-y(c) + y'(c)` at every point. -/
example (c : ℝ) : ({ α := -1, β := 1, c := c : Operator }).apply (Set.univ) (Real.exp) = 0 := by
  simp [Operator.apply_univ]

/-- With `β = 0` the operator is evaluation: `sin(π) = 0`. -/
example : ({ α := 1, β := 0, c := Real.pi : Operator }).apply (Set.univ) (Real.sin) = 0 := by
  simp [Operator.apply]

/-- With `α = 0` the operator is the derivative: `cos'(π) = -sin(π) = 0`. -/
example : ({ α := 0, β := 1, c := Real.pi : Operator }).apply (Set.univ) (Real.cos) = 0 := by
  simp [Operator.apply_univ]

/-- `exp` satisfies `2 y(0) + 3 y'(0) = 5`. -/
example : ({ α := 2, β := 3, c := 0 : Operator }).Satisfies (Set.univ) (fun _ => 5) (Real.exp) := by
  norm_num [Operator.Satisfies, Operator.apply_univ]

/-- `sin` satisfies the homogeneous Dirichlet condition `y(π) = 0`, on any domain. -/
example (s : Set (ℝ)) : ({ α := 1, β := 0, c := Real.pi : Operator }).Satisfies (s) (0)
    (Real.sin) := by
  simp [Operator.Satisfies, Operator.apply]

/-- At the endpoint `0` of `[0, 1]` the derivative is one-sided: `2 exp(0) + 3 exp'(0⁺) = 5`. -/
example : ({ α := 2, β := 3, c := 0 : Operator }).apply (Set.Icc (0) (1)) (Real.exp) = 5 := by
  rw [Operator.apply, (Real.hasDerivAt_exp (0)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (zero_lt_one) (0) (by simp))]
  norm_num

/-- The condition uses only the values on the domain: `|x|` satisfies `y'(0) = 1` within
`[0, 1]`, where it agrees with `x`, although it is not differentiable at `0`. -/
example : ({ α := 0, β := 1, c := 0 : Operator }).Satisfies (Set.Icc (0) (1)) (fun _ => 1)
    (fun x => |x|) := by
  have h : derivWithin (fun x : ℝ => |x|) (Set.Icc (0) (1)) (0) = 1 := by
    rw [derivWithin_congr (f := fun x => x) (fun x hx => abs_of_nonneg (hx.1)) (by simp)]
    exact derivWithin_id' (_) (_) (uniqueDiffOn_Icc (zero_lt_one) (0) (by simp))
  simp [Operator.Satisfies, Operator.apply, h]
