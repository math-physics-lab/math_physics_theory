module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Gronwall

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Uniqueness of solution pairs

A solution pair is determined by its initial values at `a`: a pair with `u(a) = v(a) = 0` vanishes
on `[a, b]` by the Gronwall bound (`IsSolutionPair.eq_zero_of_eq_zero`). Two solution pairs for the
same `μ` satisfying the boundary condition at `a` have proportional initial values, so they are
proportional on `[a, b]` (`IsSolutionPair.eq_mul_of_satisfiesBCa`).
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

variable {P : Problem} {μ : ℝ}

/-- `(u₁ - c u₂, v₁ - c v₂)` is a solution pair when `(u₁, v₁)` and `(u₂, v₂)` are. -/
theorem IsSolutionPair.sub_const_mul {u₁ v₁ u₂ v₂ : ℝ → ℝ} (h₁ : IsSolutionPair (P) (μ) (u₁) (v₁))
    (h₂ : IsSolutionPair (P) (μ) (u₂) (v₂)) (c : ℝ) :
    IsSolutionPair (P) (μ) (fun x => u₁ (x) - c * u₂ (x)) (fun x => v₁ (x) - c * v₂ (x)) :=
  fun x hx => ⟨((h₁ (x) (hx)).1.sub (((h₂ (x) (hx)).1).const_mul (c))).congr_deriv (by ring),
    ((h₁ (x) (hx)).2.sub (((h₂ (x) (hx)).2).const_mul (c))).congr_deriv (by ring)⟩

/-- A solution pair with zero initial values vanishes on `[a, b]`. -/
theorem IsSolutionPair.eq_zero_of_eq_zero {u v : ℝ → ℝ} (h : IsSolutionPair (P) (μ) (u) (v))
    (hu : u (P.a) = 0) (hv : v (P.a) = 0) : ∀ x ∈ Icc (P.a) (P.b), u (x) = 0 ∧ v (x) = 0 := by
  intro x hx
  obtain ⟨p₀, p₁, w₀, w₁, q₁, hp₀, -, -, hbd⟩ := exists_coeff_bounds (P)
  have hQ := abs_q_add_mul_w_le (P := P) (M := |μ|) (fun x hx => (hbd (x) (hx)).2.2.2.2)
    (fun x hx => (hbd (x) (hx)).2.2.2.1) (le_rfl)
  have := h.norm_le (hp₀) (fun x hx => (hbd (x) (hx)).1) (hQ) (x) (hx)
  rw [hu, hv, Prod.mk_zero_zero, norm_zero, zero_mul] at this
  have h0 := norm_le_zero_iff.1 (this)
  exact ⟨congrArg (Prod.fst) (h0), congrArg (Prod.snd) (h0)⟩

/-- Two solution pairs for the same `μ` with the boundary condition at `a` are proportional on
`[a, b]`, if the second one has nonzero initial values: their initial values lie on the line
`α₁ p(a) u + β₁ v = 0`, so `(u₁, v₁)(a) = c (u₂, v₂)(a)`, and `(u₁ - c u₂, v₁ - c v₂)` vanishes. -/
theorem IsSolutionPair.eq_mul_of_satisfiesBCa {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h₁ : IsSolutionPair (P) (μ) (u₁) (v₁)) (h₂ : IsSolutionPair (P) (μ) (u₂) (v₂))
    (ha₁ : SatisfiesBCa (P) (u₁) (v₁)) (ha₂ : SatisfiesBCa (P) (u₂) (v₂))
    (hne : u₂ (P.a) ≠ 0 ∨ v₂ (P.a) ≠ 0) :
    ∃ c : ℝ, ∀ x ∈ Icc (P.a) (P.b), u₁ (x) = c * u₂ (x) ∧ v₁ (x) = c * v₂ (x) := by
  have hW := ha₁.wronskian (ha₂)
  have hn : 0 < u₂ (P.a) ^ 2 + v₂ (P.a) ^ 2 := by
    rcases hne with h | h
    · have := pow_pos (abs_pos.2 (h)) (2); rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 (h)) (2); rw [sq_abs] at this; positivity
  set c := (u₁ (P.a) * u₂ (P.a) + v₁ (P.a) * v₂ (P.a)) / (u₂ (P.a) ^ 2 + v₂ (P.a) ^ 2) with hc_def
  have hu : u₁ (P.a) - c * u₂ (P.a) = 0 := by
    simp only [hc_def]
    field_simp
    linear_combination (v₂ (P.a)) * hW
  have hv : v₁ (P.a) - c * v₂ (P.a) = 0 := by
    simp only [hc_def]
    field_simp
    linear_combination (-u₂ (P.a)) * hW
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨e₁, e₂⟩ := (h₁.sub_const_mul (h₂) (c)).eq_zero_of_eq_zero (hu) (hv) (x) (hx)
  exact ⟨by linarith, by linarith⟩

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
