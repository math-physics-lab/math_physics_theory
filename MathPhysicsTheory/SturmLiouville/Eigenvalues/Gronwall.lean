module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.SolutionPair

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Gronwall estimates for solution pairs

Let `p ≥ p₀ > 0` and `|q + μ w| ≤ Q` on `[a, b]`, and put `K = 1 / p₀ + Q`. A solution pair
`(u, v)` of `u' = v / p`, `v' = -(q + μ w) u` satisfies:

* `‖(u, v)(x)‖ ≤ ‖(u, v)(a)‖ e^{K (b - a)}` (`IsSolutionPair.norm_le`);
* `u(x)² + v(x)² ≥ (u(a)² + v(a)²) e^{-K (b - a)}` (`IsSolutionPair.sq_add_sq_ge`);
* two solution pairs for `μ₁`, `μ₂` with the same initial values differ by `O(|μ₁ - μ₂|)`
  (`IsSolutionPair.abs_sub_le`).
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

variable {P : Problem} {μ : ℝ} {u v : ℝ → ℝ} {p₀ Q : ℝ}

/-- Derivatives within `[a, b]` are derivatives within `[x, ∞)` at points of `[a, b)`. -/
theorem hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup (E)] [NormedSpace (ℝ) (E)]
    {a b : ℝ} {f f' : ℝ → E}
    (hf : ∀ x ∈ Icc (a) (b), HasDerivWithinAt (f) (f' (x)) (Icc (a) (b)) (x)) :
    ∀ x ∈ Ico (a) (b), HasDerivWithinAt (f) (f' (x)) (Ici (x)) (x) :=
  fun x hx => (hf (x) (Ico_subset_Icc_self (hx))).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem (hx))

/-- `|v / p| ≤ K max (|u|, |v|)` for `p ≥ p₀ > 0` and `1 / p₀ ≤ K`. -/
theorem abs_div_le_mul_max {p₀ K p u v : ℝ} (hp₀ : 0 < p₀) (hp : p₀ ≤ p) (hK : 1 / p₀ ≤ K) :
    |v / p| ≤ K * max (|u|) (|v|) := by
  have hp' : 0 < p := hp₀.trans_le (hp)
  rw [abs_div, abs_of_pos (hp'), div_le_iff₀ (hp')]
  have h1 : 1 / p₀ * p ≥ 1 := by
    rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ (hp₀), one_mul]
    exact hp
  have hm0 : 0 ≤ max (|u|) (|v|) := (abs_nonneg (_)).trans (le_max_left (_) (_))
  calc |v| ≤ max (|u|) (|v|) := le_max_right (_) (_)
    _ ≤ (1 / p₀ * p) * max (|u|) (|v|) := le_mul_of_one_le_left (hm0) (h1)
    _ ≤ (K * p) * max (|u|) (|v|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK) (hp'.le)) (hm0)
    _ = K * max (|u|) (|v|) * p := by ring

/-- Gronwall bound from above: `‖(u, v)(x)‖ ≤ ‖(u, v)(a)‖ e^{K (b - a)}` with `K = 1 / p₀ + Q`. -/
theorem IsSolutionPair.norm_le (h : IsSolutionPair (P) (μ) (u) (v)) (hp₀ : 0 < p₀)
    (hp : ∀ x ∈ Icc (P.a) (P.b), p₀ ≤ P.L.p (x))
    (hQ : ∀ x ∈ Icc (P.a) (P.b), |P.L.q (x) + μ * P.w (x)| ≤ Q) :
    ∀ x ∈ Icc (P.a) (P.b),
      ‖(u (x), v (x))‖ ≤ ‖(u (P.a), v (P.a))‖ * Real.exp ((1 / p₀ + Q) * (P.b - P.a)) := by
  intro x hx
  have hQ0 : 0 ≤ Q := (abs_nonneg (_)).trans (hQ (P.a) (left_mem_Icc.2 (P.a_lt_b.le)))
  have hK : 0 < 1 / p₀ + Q := add_pos_of_pos_of_nonneg (one_div_pos.2 (hp₀)) (hQ0)
  have hd : ∀ x ∈ Icc (P.a) (P.b), HasDerivWithinAt (fun x => (u (x), v (x)))
      ((v (x) / P.L.p (x), -(P.L.q (x) + μ * P.w (x)) * u (x))) (Icc (P.a) (P.b)) (x) :=
    fun x hx => ((h (x) (hx)).1).prodMk ((h (x) (hx)).2)
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (ε := 0) (K := 1 / p₀ + Q)
    (fun x hx => (hd (x) (hx)).continuousWithinAt) (hasDerivWithinAt_Ici_of_Icc (hd)) (le_rfl)
    (fun x hx => by
      have hx' : x ∈ Icc (P.a) (P.b) := Ico_subset_Icc_self (hx)
      simp only [Prod.norm_def, Real.norm_eq_abs, add_zero]
      refine max_le (abs_div_le_mul_max (K := 1 / p₀ + Q) (hp₀) (hp (x) (hx'))
        (le_add_of_nonneg_right (hQ0))) (?_)
      rw [abs_mul, abs_neg]
      exact mul_le_mul ((hQ (x) (hx')).trans (le_add_of_nonneg_left ((one_div_pos.2 (hp₀)).le)))
        (le_max_left (_) (_)) (abs_nonneg (_)) (hK.le)) (x) (hx)
  rw [gronwallBound_ε0] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (?_)) (norm_nonneg (_)))
  exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) (hK.le)

/-- Gronwall bound from below: `u(x)² + v(x)² ≥ (u(a)² + v(a)²) e^{-K (b - a)}` with
`K = 1 / p₀ + Q`. The function `(u² + v²) e^{K (x - a)}` is nondecreasing, since
`(u² + v²)' = 2 u v (1 / p - (q + μ w)) ≥ -K (u² + v²)`. -/
theorem IsSolutionPair.sq_add_sq_ge (h : IsSolutionPair (P) (μ) (u) (v)) (hp₀ : 0 < p₀)
    (hp : ∀ x ∈ Icc (P.a) (P.b), p₀ ≤ P.L.p (x))
    (hQ : ∀ x ∈ Icc (P.a) (P.b), |P.L.q (x) + μ * P.w (x)| ≤ Q) :
    ∀ x ∈ Icc (P.a) (P.b), (u (P.a) ^ 2 + v (P.a) ^ 2) * Real.exp (-((1 / p₀ + Q) * (P.b - P.a))) ≤
      u (x) ^ 2 + v (x) ^ 2 := by
  intro x hx
  set s := Icc (P.a) (P.b) with hs_def
  have ha_mem : P.a ∈ s := left_mem_Icc.2 (P.a_lt_b.le)
  set K := 1 / p₀ + Q with hK_def
  have hQ0 : 0 ≤ Q := (abs_nonneg (_)).trans (hQ (P.a) (ha_mem))
  have hK : 0 < K := add_pos_of_pos_of_nonneg (one_div_pos.2 (hp₀)) (hQ0)
  set H := fun x => (u (x) ^ 2 + v (x) ^ 2) * Real.exp (K * (x - P.a)) with hH_def
  -- `H' = (2 u v c + K (u² + v²)) e^{K (x - a)}` with `c = 1 / p - (q + μ w)`.
  set c := fun x => 1 / P.L.p (x) - (P.L.q (x) + μ * P.w (x)) with hc_def
  have hH : ∀ x ∈ s, HasDerivWithinAt (H) ((2 * u (x) * v (x) * c (x) +
      K * (u (x) ^ 2 + v (x) ^ 2)) * Real.exp (K * (x - P.a))) (s) (x) := fun x hx => by
    have h₁ := ((h (x) (hx)).1).mul ((h (x) (hx)).1)
    have h₂ := ((h (x) (hx)).2).mul ((h (x) (hx)).2)
    have h₃ := (((hasDerivAt_id' (x)).sub_const (P.a)).const_mul (K)).exp
    have := (h₁.add (h₂)).mul (h₃.hasDerivWithinAt)
    simp only [← sq] at this
    refine this.congr_deriv (?_)
    simp only [hc_def, Pi.add_apply, Pi.pow_apply]
    ring
  have hmono : MonotoneOn (H) (s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (_) (_))
      (fun x hx => (hH (x) (hx)).continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact ((hH (x) (Ioo_subset_Icc_self (hx))).hasDerivAt
        (Icc_mem_nhds (hx.1) (hx.2))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      have hx' : x ∈ s := Ioo_subset_Icc_self (hx)
      rw [((hH (x) (hx')).hasDerivAt (Icc_mem_nhds (hx.1) (hx.2))).deriv]
      have he := Real.exp_pos (K * (x - P.a))
      have hpx := hp₀.trans_le (hp (x) (hx'))
      -- `|2 u v c| ≤ K (u² + v²)`.
      have hc : |c (x)| ≤ K := by
        have h1 : 1 / P.L.p (x) ≤ 1 / p₀ := one_div_le_one_div_of_le (hp₀) (hp (x) (hx'))
        have h0 : 0 < 1 / P.L.p (x) := one_div_pos.2 (hpx)
        simp only [hK_def, hc_def]
        calc |1 / P.L.p (x) - (P.L.q (x) + μ * P.w (x))|
            ≤ |1 / P.L.p (x)| + |P.L.q (x) + μ * P.w (x)| := abs_sub (_) (_)
          _ ≤ _ := by rw [abs_of_pos (h0)]; linarith [hQ (x) (hx')]
      have huv : |2 * u (x) * v (x)| ≤ u (x) ^ 2 + v (x) ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (u (x) + v (x)), sq_nonneg (u (x) - v (x))]
      have h1 : |2 * u (x) * v (x) * c (x)| ≤ (u (x) ^ 2 + v (x) ^ 2) * K := by
        rw [abs_mul]
        exact mul_le_mul (huv) (hc) (abs_nonneg (_)) (by positivity)
      have h2 := neg_abs_le (2 * u (x) * v (x) * c (x))
      exact mul_nonneg (by linarith) (he.le)
  have := hmono (ha_mem) (hx) (hx.1)
  simp only [hH_def, sub_self, mul_zero, Real.exp_zero, mul_one] at this
  calc (u (P.a) ^ 2 + v (P.a) ^ 2) * Real.exp (-(K * (P.b - P.a)))
      ≤ (u (P.a) ^ 2 + v (P.a) ^ 2) * Real.exp (-(K * (x - P.a))) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (?_)) (by positivity)
        have := mul_le_mul_of_nonneg_left (show x - P.a ≤ P.b - P.a by linarith [hx.2]) (hK.le)
        linarith
    _ ≤ u (x) ^ 2 + v (x) ^ 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos (_))]
        exact this

/-- Continuous dependence on `μ`: two solution pairs for `μ₁`, `μ₂` with the same initial values
satisfy `|u₁ - u₂| ≤ |μ₁ - μ₂| w₁ B / K (e^{K (b - a)} - 1)`, where `K = 1 / p₀ + Q`,
`|q + μ₁ w| ≤ Q`, `w ≤ w₁` and `|u₂| ≤ B`. -/
theorem IsSolutionPair.abs_sub_le {μ₁ μ₂ : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h₁ : IsSolutionPair (P) (μ₁) (u₁) (v₁)) (h₂ : IsSolutionPair (P) (μ₂) (u₂) (v₂))
    (hp₀ : 0 < p₀) (hp : ∀ x ∈ Icc (P.a) (P.b), p₀ ≤ P.L.p (x))
    (hQ : ∀ x ∈ Icc (P.a) (P.b), |P.L.q (x) + μ₁ * P.w (x)| ≤ Q) {w₁ B : ℝ}
    (hw : ∀ x ∈ Icc (P.a) (P.b), P.w (x) ≤ w₁) (hB : ∀ x ∈ Icc (P.a) (P.b), |u₂ (x)| ≤ B)
    (hu : u₁ (P.a) = u₂ (P.a)) (hv : v₁ (P.a) = v₂ (P.a)) :
    ∀ x ∈ Icc (P.a) (P.b), |u₁ (x) - u₂ (x)| ≤
      |μ₁ - μ₂| * w₁ * B / (1 / p₀ + Q) * (Real.exp ((1 / p₀ + Q) * (P.b - P.a)) - 1) := by
  intro x hx
  set s := Icc (P.a) (P.b) with hs_def
  have ha_mem : P.a ∈ s := left_mem_Icc.2 (P.a_lt_b.le)
  set K := 1 / p₀ + Q with hK_def
  have hQ0 : 0 ≤ Q := (abs_nonneg (_)).trans (hQ (P.a) (ha_mem))
  have hK : 0 < K := add_pos_of_pos_of_nonneg (one_div_pos.2 (hp₀)) (hQ0)
  have hB0 : 0 ≤ B := (abs_nonneg (_)).trans (hB (P.a) (ha_mem))
  have hw₁ : 0 ≤ w₁ := (P.assumptions.w_pos (P.a) (ha_mem)).le.trans (hw (P.a) (ha_mem))
  have hd : ∀ x ∈ s, HasDerivWithinAt (fun x => (u₁ (x) - u₂ (x), v₁ (x) - v₂ (x)))
      (((v₁ (x) - v₂ (x)) / P.L.p (x),
        -(P.L.q (x) + μ₁ * P.w (x)) * (u₁ (x) - u₂ (x)) - (μ₁ - μ₂) * P.w (x) * u₂ (x)))
      (s) (x) := fun x hx => by
    have := ((h₁ (x) (hx)).1.sub ((h₂ (x) (hx)).1)).prodMk
      ((h₁ (x) (hx)).2.sub ((h₂ (x) (hx)).2))
    convert this using 2 <;> ring
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ := 0) (K := K) (ε := |μ₁ - μ₂| * w₁ * B)
    (fun x hx => (hd (x) (hx)).continuousWithinAt) (hasDerivWithinAt_Ici_of_Icc (hd))
    (by simp [hu, hv])
    (fun x hx => by
      have hx' : x ∈ s := Ico_subset_Icc_self (hx)
      have hwx := P.assumptions.w_pos (x) (hx')
      simp only [Prod.norm_def, Real.norm_eq_abs]
      have h1 := abs_div_le_mul_max (u := u₁ (x) - u₂ (x)) (v := v₁ (x) - v₂ (x)) (hp₀)
        (hp (x) (hx')) (le_add_of_nonneg_right (hQ0))
      have e1 : |-(P.L.q (x) + μ₁ * P.w (x)) * (u₁ (x) - u₂ (x))| ≤
          K * max (|u₁ (x) - u₂ (x)|) (|v₁ (x) - v₂ (x)|) := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul ((hQ (x) (hx')).trans (le_add_of_nonneg_left ((one_div_pos.2 (hp₀)).le)))
          (le_max_left (_) (_)) (abs_nonneg (_)) (hK.le)
      have e2 : |(μ₁ - μ₂) * P.w (x) * u₂ (x)| ≤ |μ₁ - μ₂| * w₁ * B := by
        rw [abs_mul, abs_mul, abs_of_pos (hwx)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hw (x) (hx')) (abs_nonneg (_)))
          (hB (x) (hx')) (abs_nonneg (_)) (mul_nonneg (abs_nonneg (_)) (hw₁))
      exact max_le ((h1).trans (le_add_of_nonneg_right (by positivity)))
        ((abs_sub (_) (_)).trans (add_le_add (e1) (e2)))) (x) (hx)
  simp only [gronwallBound_of_K_ne_0 (hK.ne'), zero_mul, zero_add] at hg
  refine le_trans (?_) (hg.trans (mul_le_mul_of_nonneg_left (?_) (by positivity)))
  · simp only [Prod.norm_def, Real.norm_eq_abs]
    exact le_max_left (_) (_)
  · have := mul_le_mul_of_nonneg_left (show x - P.a ≤ P.b - P.a by linarith [hx.2]) (hK.le)
    linarith [Real.exp_le_exp.2 (this)]

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
