module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.SolutionPair

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Nonnegativity of the eigenvalues

The Rayleigh quotient argument: for a solution pair `(u, v)` with the boundary conditions, the
Rayleigh integrand `R = v² / p - q u² - μ w u²` is the derivative of `u v`, so
`∫ₐᵇ R = u(b) v(b) - u(a) v(a) ≤ 0` (`IsSolutionPair.integral_rayleigh_nonpos`). With `q ≤ 0` and
`w > 0`, a negative `μ` would make `R ≥ 0`, and `R > 0` where an eigenfunction is nonzero, so every
eigenvalue is nonnegative (`eigenvalue_nonneg`).

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2.4 "The Rayleigh Quotient".
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

variable {P : Problem} {μ : ℝ} {u v : ℝ → ℝ}

/-- The Rayleigh integrand `v² / p - q u² - μ w u²` of a solution pair is continuous on `[a, b]`. -/
theorem IsSolutionPair.continuousOn_rayleigh (h : IsSolutionPair (P) (μ) (u) (v)) :
    ContinuousOn
      (fun x => v (x) ^ 2 / P.L.p (x) - P.L.q (x) * u (x) ^ 2 - μ * P.w (x) * u (x) ^ 2)
      (Icc (P.a) (P.b)) :=
  (((h.continuousOn_snd.pow (2)).div (P.assumptions.p_contDiffOn.continuousOn)
    (fun x hx => (P.assumptions.p_pos (x) (hx)).ne')).sub
    ((P.assumptions.q_continuousOn).mul ((h.continuousOn_fst).pow (2)))).sub
    ((continuousOn_const.mul (P.assumptions.w_continuousOn)).mul ((h.continuousOn_fst).pow (2)))

/-- The Rayleigh inequality: for a solution pair with the boundary conditions,
`∫ₐᵇ (v² / p - q u² - μ w u²) = [u v]ₐᵇ ≤ 0`. -/
theorem IsSolutionPair.integral_rayleigh_nonpos (h : IsSolutionPair (P) (μ) (u) (v))
    (ha : SatisfiesBCa (P) (u) (v)) (hb : SatisfiesBCb (P) (u) (v)) :
    ∫ x in (P.a)..(P.b),
      (v (x) ^ 2 / P.L.p (x) - P.L.q (x) * u (x) ^ 2 - μ * P.w (x) * u (x) ^ 2) ≤ 0 := by
  rw [integral_eq_sub_of_hasDerivWithinAt_Icc (P.a_lt_b.le) (f := fun x => u (x) * v (x))
    (fun x hx => ((h (x) (hx)).1.mul ((h (x) (hx)).2)).congr_deriv (by ring))
    (h.continuousOn_rayleigh)]
  linarith [ha.mul_nonneg, hb.mul_nonpos]

/-- Every eigenvalue is nonnegative. If `μ < 0`, the Rayleigh integrand of an eigenfunction is
nonnegative and positive where the eigenfunction is nonzero, so its integral is positive,
contradicting the Rayleigh inequality. -/
theorem eigenvalue_nonneg (hμ : μ ∈ eigenvalueSet (P)) : 0 ≤ μ := by
  obtain ⟨y, hsol, x₀, hx₀, hy₀⟩ := hμ
  obtain ⟨h, ha, hb⟩ := isSolutionPair_of_isSolution (hsol)
  set s := Icc (P.a) (P.b) with hs_def
  by_contra hμ
  push Not at hμ
  have hpos := intervalIntegral.integral_pos (P.a_lt_b) (h.continuousOn_rayleigh)
    (fun x hx => by
      have hx' : x ∈ s := Ioc_subset_Icc_self (hx)
      have := div_nonneg (sq_nonneg (P.L.p (x) * derivWithin (y) (s) (x)))
        (le_of_lt (P.assumptions.p_pos (x) (hx')))
      have := mul_nonneg (neg_nonneg.2 (P.assumptions.q_nonpos (x) (hx'))) (sq_nonneg (y (x)))
      have := mul_nonneg (mul_nonneg (neg_nonneg.2 (hμ.le))
        (le_of_lt (P.assumptions.w_pos (x) (hx')))) (sq_nonneg (y (x)))
      linarith)
    ⟨x₀, hx₀, by
      have := div_nonneg (sq_nonneg (P.L.p (x₀) * derivWithin (y) (s) (x₀)))
        (le_of_lt (P.assumptions.p_pos (x₀) (hx₀)))
      have := mul_nonneg (neg_nonneg.2 (P.assumptions.q_nonpos (x₀) (hx₀))) (sq_nonneg (y (x₀)))
      have := mul_pos (mul_pos (neg_pos.2 (hμ)) (P.assumptions.w_pos (x₀) (hx₀)))
        (pow_pos (abs_pos.2 (hy₀)) (2))
      rw [sq_abs] at this
      linarith⟩
  linarith [h.integral_rayleigh_nonpos (ha) (hb)]

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
