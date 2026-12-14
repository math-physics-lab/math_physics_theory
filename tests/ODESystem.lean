import MathPhysicsTheory

/-! Tests for `MathPhysicsTheory.ODESystem`. -/

open MathPhysicsTheory

/-- `p ↦ Y j k` is analytic: it is a continuous linear map. -/
lemma analyticAt_coord (j : Fin (2)) (k : Fin (3)) (p : ℂ × ((_ : Fin (2)) → Fin (3) → ℂ)) :
    AnalyticAt (ℂ) (fun p : ℂ × ((_ : Fin (2)) → Fin (3) → ℂ) => p.2 (j) (k)) (p) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (3) => ℂ) (k)).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (2) => Fin (3) → ℂ) (j)).comp
      (ContinuousLinearMap.snd (ℂ) (ℂ) (Fin (2) → Fin (3) → ℂ)))).analyticAt (p)

/-- The system `x'' + y = 0`, `y'' + x = 0`: two equations of second order, `y₀ = x`, `y₁ = y`. -/
noncomputable def coupled : ODESystem where
  m := 2
  n := fun _ => 2
  F := ![fun p => p.2 (0) (2) + p.2 (1) (0), fun p => p.2 (1) (2) + p.2 (0) (0)]
  assumptions := {
    analytic_F := by
      intro i p _
      fin_cases i
      · exact (analyticAt_coord (0) (2) (p)).add (analyticAt_coord (1) (0) (p))
      · exact (analyticAt_coord (1) (2) (p)).add (analyticAt_coord (0) (0) (p)) }

lemma iteratedDeriv_cexp (k : ℕ) : iteratedDeriv (k) (Complex.exp) = Complex.exp := by
  simpa using iteratedDeriv_cexp_const_mul (k) (1)

/-- `x = exp`, `y = -exp` solves the system. -/
example : coupled.IsSolution (![Complex.exp, fun t => -Complex.exp (t)]) := by
  refine ⟨?_, fun t i => ?_⟩
  · intro j
    fin_cases j
    · exact Complex.differentiable_exp
    · exact Complex.differentiable_exp.neg
  · fin_cases i <;> simp [coupled, iteratedDeriv_cexp]

/-- `x = exp`, `y = exp` does not: `x'' + y = 2 exp ≠ 0`. -/
example : ¬ coupled.IsSolution (![Complex.exp, Complex.exp]) := by
  rintro ⟨-, h⟩
  have := h (0) (0 : Fin (2))
  simp [coupled, iteratedDeriv_cexp] at this
