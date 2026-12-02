module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Crossing

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Dependence of the Prüfer angle on the parameter

Let `φ_ℓ` be the Prüfer angle with scale `1`, `φ' = cos² φ / p + (q + ℓ w) sin² φ`, and a fixed
initial value. The right side grows with `ℓ` (`prufer_sub_prufer`), and:

* `φ_ℓ` is nondecreasing in `ℓ` (`le_of_prufer_le`, a barrier argument with
  `φ₂ + δ e^{(K + 1) (x - a)}`);
* `φ_ℓ(b)` is strictly increasing in `ℓ` (`lt_of_prufer_lt`): `d = φ₂ - φ₁ ≥ 0` has
  `(d e^{K (x - a)})' ≥ (ℓ₂ - ℓ₁) w sin² φ₁ e^{K (x - a)}`, which is positive somewhere;
* `φ_ℓ(b)` depends continuously on `ℓ` (`continuous_prufer_right`);
* `φ_ℓ(b) → 0` as `ℓ → -∞` (`exists_prufer_lt`): for `ℓ` very negative the right side is very
  negative while `sin² φ ≥ sin² ε`, so the angle falls below `ε` and stays there.

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2
  "Properties of Sturm-Liouville Eigenvalue Problems".
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

variable {P : Problem}

/-- The Prüfer right side with scale `1` grows with `ℓ`:
`prufer ℓ₂ - prufer ℓ₁ = (ℓ₂ - ℓ₁) w sin² φ`. -/
theorem prufer_sub_prufer (P : Problem) (ℓ₁ ℓ₂ x φ : ℝ) :
    prufer (P) (1) (ℓ₂) (x) (φ) - prufer (P) (1) (ℓ₁) (x) (φ) =
      (ℓ₂ - ℓ₁) * P.w (x) * Real.sin (φ) ^ 2 := by
  rw [prufer_one, prufer_one]
  ring

/-- Upper bound for the Prüfer angle: if `prufer ≤ m` along `φ` on `[a, b]`, then
`φ(b) ≤ φ(a) + m (b - a)`. -/
theorem le_add_mul_of_prufer {σ ℓ m : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (σ) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) (x))
    (hm : ∀ x ∈ Icc (P.a) (P.b), prufer (P) (σ) (ℓ) (x) (φ (x)) ≤ m) :
    φ (P.b) ≤ φ (P.a) + m * (P.b - P.a) := by
  have hab := P.a_lt_b
  have hc := continuousOn_prufer_comp (P) (σ) (ℓ)
    (fun x hx => (hφ (x) (hx)).continuousWithinAt)
  have hint := integral_eq_sub_of_hasDerivWithinAt_Icc (hab.le) (hφ) (hc)
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (hab.le)
    (g := fun _ => m) ((hc).intervalIntegrable_of_Icc (hab.le)) (intervalIntegrable_const) (hm)
  rw [intervalIntegral.integral_const, smul_eq_mul, hint] at this
  linarith

/-- Comparison: for `ℓ₁ ≤ ℓ₂` and `φ₁(a) ≤ φ₂(a)`, the Prüfer angles satisfy `φ₁ ≤ φ₂` on
`[a, b]`. With the Lipschitz constant `K` of `prufer ℓ₂`, `φ₁ < φ₂ + δ e^{(K + 1) (x - a)}` is kept
by the barrier argument for every `δ > 0`. -/
theorem le_of_prufer_le {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ₁) (prufer (P) (1) (ℓ₁) (x) (φ₁ (x))) (Icc (P.a) (P.b)) (x))
    (hφ₂ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ₂) (prufer (P) (1) (ℓ₂) (x) (φ₂ (x))) (Icc (P.a) (P.b)) (x))
    (ha : φ₁ (P.a) ≤ φ₂ (P.a)) : ∀ x ∈ Icc (P.a) (P.b), φ₁ (x) ≤ φ₂ (x) := by
  set s := Icc (P.a) (P.b) with hs_def
  obtain ⟨p₀, p₁, w₀, w₁, q₁, hp₀, -, -, hbd⟩ := exists_coeff_bounds (P)
  have hQ := abs_q_add_mul_w_le (P := P) (M := |ℓ₂|) (fun x hx => (hbd (x) (hx)).2.2.2.2)
    (fun x hx => (hbd (x) (hx)).2.2.2.1) (le_rfl)
  set K := 2 * (1 / p₀ + (q₁ + |ℓ₂| * w₁) / 1) with hK_def
  have hK : 0 ≤ K := by
    have := (abs_nonneg (_)).trans (hQ (P.a) (left_mem_Icc.2 (P.a_lt_b.le)))
    positivity
  intro x hx
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  set E := fun y => Real.exp ((K + 1) * (y - P.a)) with hE_def
  have hEd : ∀ y, HasDerivAt (E) (E (y) * (K + 1)) (y) := fun y => by
    have := (((hasDerivAt_id (y)).sub_const (P.a)).const_mul (K + 1)).exp
    simpa using this
  set δ := ε / E (x) with hδ_def
  have hδ : 0 < δ := div_pos (hε) (Real.exp_pos (_))
  have hbar := image_le_of_deriv_right_lt_deriv_boundary' (f := φ₁)
    (f' := fun x => prufer (P) (1) (ℓ₁) (x) (φ₁ (x))) (B := fun y => φ₂ (y) + δ * E (y))
    (B' := fun y => prufer (P) (1) (ℓ₂) (y) (φ₂ (y)) + δ * (E (y) * (K + 1)))
    (fun y hy => (hφ₁ (y) (hy)).continuousWithinAt) (hasDerivWithinAt_Ici_of_Icc (hφ₁))
    (by simp only [hE_def, sub_self, mul_zero, Real.exp_zero, mul_one]; linarith)
    (fun y hy => ((hφ₂ (y) (hy)).continuousWithinAt).add
      (((hEd (y)).continuousAt.continuousWithinAt).const_mul (δ)))
    (fun y hy => (hasDerivWithinAt_Ici_of_Icc (hφ₂) (y) (hy)).add
      (((hEd (y)).hasDerivWithinAt).const_mul (δ)))
    (fun y hy e => by
      have hy' : y ∈ s := Ico_subset_Icc_self (hy)
      have hEy : 0 < E (y) := Real.exp_pos (_)
      have h1 := prufer_sub_prufer (P) (ℓ₁) (ℓ₂) (y) (φ₁ (y))
      have h2 : 0 ≤ (ℓ₂ - ℓ₁) * P.w (y) * Real.sin (φ₁ (y)) ^ 2 :=
        mul_nonneg (mul_nonneg (sub_nonneg.2 (hℓ)) ((P.assumptions.w_pos (y) (hy')).le))
          (sq_nonneg (_))
      have h3 := abs_prufer_sub_le (one_pos) (hp₀) ((hbd (y) (hy')).1) (hQ (y) (hy'))
        (φ₁ (y)) (φ₂ (y))
      rw [e, show φ₂ (y) + δ * E (y) - φ₂ (y) = δ * E (y) by ring,
        abs_of_pos (mul_pos (hδ) (hEy))] at h3
      rw [← hK_def] at h3
      have h4 := (le_abs_self (_)).trans (h3)
      rw [← e] at h4
      have h5 : δ * (E (y) * (K + 1)) = K * (δ * E (y)) + δ * E (y) := by ring
      linarith [mul_pos (hδ) (hEy)])
    (hx)
  have hEx : E (x) ≠ 0 := (Real.exp_pos (_)).ne'
  rwa [hδ_def, div_mul_cancel₀ (ε) (hEx)] at hbar

/-- Strict comparison: for `ℓ₁ < ℓ₂` and `φ₁(a) ≤ φ₂(a)`, the Prüfer angles satisfy
`φ₁(b) < φ₂(b)`. With `d = φ₂ - φ₁ ≥ 0` and the Lipschitz constant `K` of `prufer ℓ₂`,
`(d e^{K (x - a)})' ≥ (ℓ₂ - ℓ₁) w sin² φ₁ e^{K (x - a)}`, whose integral is positive since
`sin φ₁` does not vanish identically (at a zero of `sin φ₁`, `(sin φ₁)' = ± 1 / p`). -/
theorem lt_of_prufer_lt {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ < ℓ₂) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ₁) (prufer (P) (1) (ℓ₁) (x) (φ₁ (x))) (Icc (P.a) (P.b)) (x))
    (hφ₂ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ₂) (prufer (P) (1) (ℓ₂) (x) (φ₂ (x))) (Icc (P.a) (P.b)) (x))
    (ha : φ₁ (P.a) ≤ φ₂ (P.a)) : φ₁ (P.b) < φ₂ (P.b) := by
  have hab := P.a_lt_b
  set s := Icc (P.a) (P.b) with hs_def
  have ha_mem : P.a ∈ s := left_mem_Icc.2 (hab.le)
  have hle := le_of_prufer_le (hℓ.le) (hφ₁) (hφ₂) (ha)
  obtain ⟨p₀, p₁, w₀, w₁, q₁, hp₀, -, -, hbd⟩ := exists_coeff_bounds (P)
  have hQ := abs_q_add_mul_w_le (P := P) (M := |ℓ₂|) (fun x hx => (hbd (x) (hx)).2.2.2.2)
    (fun x hx => (hbd (x) (hx)).2.2.2.1) (le_rfl)
  set K := 2 * (1 / p₀ + (q₁ + |ℓ₂| * w₁) / 1) with hK_def
  set E := fun y => Real.exp (K * (y - P.a)) with hE_def
  have hEd : ∀ y, HasDerivAt (E) (E (y) * K) (y) := fun y => by
    have := (((hasDerivAt_id (y)).sub_const (P.a)).const_mul (K)).exp
    simpa using this
  have hEc : Continuous (E) := continuous_iff_continuousAt.2 (fun y => (hEd (y)).continuousAt)
  have hφ₁c : ContinuousOn (φ₁) (s) := fun x hx => (hφ₁ (x) (hx)).continuousWithinAt
  have hφ₂c : ContinuousOn (φ₂) (s) := fun x hx => (hφ₂ (x) (hx)).continuousWithinAt
  set H := fun x => (ℓ₂ - ℓ₁) * P.w (x) * Real.sin (φ₁ (x)) ^ 2 * E (x) with hH_def
  have hHc : ContinuousOn (H) (s) :=
    ((continuousOn_const.mul (P.assumptions.w_continuousOn)).mul
      ((Real.continuous_sin.comp_continuousOn (hφ₁c)).pow (2))).mul (hEc.continuousOn)
  -- `∫ₐᵇ H ≤ d(b) E(b) - d(a)`.
  have hint := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (hab.le)
    (g := fun x => (φ₂ (x) - φ₁ (x)) * E (x))
    (g' := fun x => (prufer (P) (1) (ℓ₂) (x) (φ₂ (x)) - prufer (P) (1) (ℓ₁) (x) (φ₁ (x))) *
      E (x) + (φ₂ (x) - φ₁ (x)) * (E (x) * K))
    ((hφ₂c.sub (hφ₁c)).mul (hEc.continuousOn))
    (fun x hx => by
      have hx' : x ∈ s := Ioo_subset_Icc_self (hx)
      have hn := Icc_mem_nhds (hx.1) (hx.2)
      exact ((((hφ₂ (x) (hx')).hasDerivAt (hn)).sub ((hφ₁ (x) (hx')).hasDerivAt (hn))).mul
        (hEd (x))).hasDerivWithinAt)
    ((hHc).integrableOn_Icc)
    (fun x hx => by
      have hx' : x ∈ s := Ioo_subset_Icc_self (hx)
      have hEx : 0 < E (x) := Real.exp_pos (_)
      have h1 := prufer_sub_prufer (P) (ℓ₁) (ℓ₂) (x) (φ₁ (x))
      have h3 := abs_prufer_sub_le (one_pos) (hp₀) ((hbd (x) (hx')).1) (hQ (x) (hx'))
        (φ₂ (x)) (φ₁ (x))
      rw [abs_of_nonneg (sub_nonneg.2 (hle (x) (hx'))), ← hK_def] at h3
      have h4 := neg_abs_le (prufer (P) (1) (ℓ₂) (x) (φ₂ (x)) - prufer (P) (1) (ℓ₂) (x) (φ₁ (x)))
      simp only [hH_def]
      nlinarith)
  -- `sin φ₁` does not vanish identically on `[a, b]`.
  have hsin : ∃ c ∈ s, Real.sin (φ₁ (c)) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 := (hφ₁ (P.a) (ha_mem)).sin
    have h2 : HasDerivWithinAt (fun x => Real.sin (φ₁ (x))) (0) (s) (P.a) :=
      (hasDerivWithinAt_const (P.a) (s) (0)).congr (hc) (hc (P.a) (ha_mem))
    have e := (uniqueDiffOn_Icc (hab) (P.a) (ha_mem)).eq_deriv (s) (h1) (h2)
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (hc (P.a) (ha_mem))
    rw [← hk, prufer_int_mul_pi] at e
    have hcos : Real.cos (k * Real.pi) ≠ 0 := by
      intro h0
      have := Real.sin_sq_add_cos_sq (k * Real.pi)
      rw [Real.sin_int_mul_pi, h0] at this
      norm_num at this
    exact mul_ne_zero (hcos) ((one_div_pos.2 (P.assumptions.p_pos (P.a) (ha_mem))).ne') (e)
  obtain ⟨c, hc, hc0⟩ := hsin
  have hpos := intervalIntegral.integral_pos (hab) (hHc)
    (fun x hx => by
      have hx' : x ∈ s := Ioc_subset_Icc_self (hx)
      exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 (hℓ.le))
        ((P.assumptions.w_pos (x) (hx')).le)) (sq_nonneg (_))) ((Real.exp_pos (_)).le))
    ⟨c, hc, mul_pos (mul_pos (mul_pos (sub_pos.2 (hℓ)) (P.assumptions.w_pos (c) (hc)))
      (pow_pos (abs_pos.2 (hc0)) (2) |>.trans_eq (sq_abs (_)))) (Real.exp_pos (_))⟩
  simp only [hE_def, sub_self, mul_zero, Real.exp_zero, mul_one] at hint
  by_contra hcon
  push Not at hcon
  have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hcon))
    ((Real.exp_pos (K * (P.b - P.a))).le)
  linarith

/-- The Prüfer angle at `b` depends continuously on `ℓ`, for a fixed initial value. -/
theorem continuous_prufer_right {θ₀ : ℝ} {Φ : ℝ → ℝ → ℝ} (hΦa : ∀ ℓ, Φ (ℓ) (P.a) = θ₀)
    (hΦ : ∀ ℓ, ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (Φ (ℓ)) (prufer (P) (1) (ℓ) (x) (Φ (ℓ) (x))) (Icc (P.a) (P.b)) (x)) :
    Continuous (fun ℓ => Φ (ℓ) (P.b)) := by
  obtain ⟨p₀, p₁, w₀, w₁, q₁, hp₀, -, -, hbd⟩ := exists_coeff_bounds (P)
  rw [continuous_iff_continuousAt]
  intro ℓ
  have hQ := abs_q_add_mul_w_le (P := P) (M := |ℓ|) (fun x hx => (hbd (x) (hx)).2.2.2.2)
    (fun x hx => (hbd (x) (hx)).2.2.2.1) (le_rfl)
  set K := 2 * (1 / p₀ + (q₁ + |ℓ| * w₁) / 1) with hK_def
  set B : ℝ → ℝ := fun ℓ' => w₁ * |ℓ' - ℓ| / K * (Real.exp (K * (P.b - P.a)) - 1) with hB_def
  have hbound : ∀ ℓ', |Φ (ℓ') (P.b) - Φ (ℓ) (P.b)| ≤ B (ℓ') := fun ℓ' => by
    have := abs_sub_le_of_prufer (one_pos) (hp₀) (fun x hx => (hbd (x) (hx)).1)
      (fun x hx => (hbd (x) (hx)).2.2.2.2) (fun x hx => (hbd (x) (hx)).2.2.2.1) (hQ)
      (hΦ (ℓ')) (hΦ (ℓ))
    simpa [hΦa, hB_def, hK_def] using this
  have hc : Continuous (B) := by
    simp only [hB_def]
    fun_prop
  have hlim := hc.tendsto (ℓ)
  simp only [hB_def, sub_self, abs_zero, mul_zero, zero_div, zero_mul] at hlim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun ℓ' => norm_nonneg (_)) (fun ℓ' => ?_) (hlim)
  rw [Real.norm_eq_abs]
  exact hbound (ℓ')

/-- `sin² t ≥ sin² ε` for `t ∈ [ε, π - ε]`, `0 < ε ≤ π / 2`. -/
theorem sin_sq_le_sin_sq {ε t : ℝ} (hε : 0 < ε) (hεπ : ε ≤ Real.pi / 2)
    (ht : t ∈ Icc (ε) (Real.pi - ε)) : Real.sin (ε) ^ 2 ≤ Real.sin (t) ^ 2 := by
  have hs : 0 < Real.sin (ε) := Real.sin_pos_of_pos_of_lt_pi (hε) (by linarith [Real.pi_pos])
  refine pow_le_pow_left₀ (hs.le) (?_) (2)
  rcases le_total (t) (Real.pi / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (h) (ht.1)
  · rw [← Real.sin_pi_sub (t)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [ht.2])

/-- The Prüfer angle at `b` tends to `0` as `ℓ → -∞`: for every `ε > 0` there is `ℓ` such that
every Prüfer angle for `ℓ` with `φ(a) ≤ π / 2` has `φ(b) < ε`. With `ε' = min (ε / 2) (π / 4)`
and `ℓ` very negative, the right side is `≤ -π / (b - a)` while `φ ∈ [ε', π - ε']`; so `φ` stays
below `π - ε'`, falls below `ε'` somewhere, and stays below `ε'` after. -/
theorem exists_prufer_lt (P : Problem) {ε : ℝ} (hε : 0 < ε) : ∃ ℓ : ℝ, ∀ φ : ℝ → ℝ,
    φ (P.a) ≤ Real.pi / 2 → (∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (1) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) (x)) →
    φ (P.b) < ε := by
  have hab := P.a_lt_b
  have hπ := Real.pi_pos
  set s := Icc (P.a) (P.b) with hs_def
  obtain ⟨p₀, p₁, w₀, w₁, q₁, hp₀, hw₀, -, hbd⟩ := exists_coeff_bounds (P)
  set ε' := min (ε / 2) (Real.pi / 4) with hε'_def
  have hε' : 0 < ε' := lt_min (by linarith) (by linarith)
  have hε'π : ε' ≤ Real.pi / 4 := min_le_right (_) (_)
  have hε'ε : ε' < ε := (min_le_left (_) (_)).trans_lt (by linarith)
  set s₀ := Real.sin (ε') ^ 2 with hs₀_def
  have hs₀ : 0 < s₀ := pow_pos (Real.sin_pos_of_pos_of_lt_pi (hε') (by linarith)) (2)
  set L := P.b - P.a with hL_def
  have hL : 0 < L := sub_pos.2 (hab)
  set M := Real.pi / L with hM_def
  have hM : 0 < M := div_pos (hπ) (hL)
  set ℓ := -(1 / p₀ + M) / (w₀ * s₀) with hℓ_def
  have hℓ : ℓ < 0 := div_neg_of_neg_of_pos (by have := one_div_pos.2 (hp₀); linarith)
    (mul_pos (hw₀) (hs₀))
  -- Where `sin² φ ≥ s₀`, the right side is at most `-M`.
  have key : ∀ x ∈ s, ∀ t, s₀ ≤ Real.sin (t) ^ 2 → prufer (P) (1) (ℓ) (x) (t) ≤ -M := by
    intro x hx t ht
    have hpx := P.assumptions.p_pos (x) (hx)
    have hwx := P.assumptions.w_pos (x) (hx)
    have h1 : Real.cos (t) ^ 2 / P.L.p (x) ≤ 1 / p₀ :=
      (div_le_div_of_nonneg_right (Real.cos_sq_le_one (t)) (hpx.le)).trans
        (one_div_le_one_div_of_le (hp₀) ((hbd (x) (hx)).1))
    have h2 : P.L.q (x) * Real.sin (t) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (P.assumptions.q_nonpos (x) (hx)) (sq_nonneg (_))
    have h3 : w₀ * s₀ ≤ P.w (x) * Real.sin (t) ^ 2 :=
      mul_le_mul ((hbd (x) (hx)).2.2.1) (ht) (hs₀.le) (hwx.le)
    have h4 : ℓ * (P.w (x) * Real.sin (t) ^ 2) ≤ ℓ * (w₀ * s₀) :=
      mul_le_mul_of_nonpos_left (h3) (hℓ.le)
    have h5 : ℓ * (w₀ * s₀) = -(1 / p₀ + M) := by
      simp only [hℓ_def]
      field_simp
    have e : prufer (P) (1) (ℓ) (x) (t) = Real.cos (t) ^ 2 / P.L.p (x) +
        P.L.q (x) * Real.sin (t) ^ 2 + ℓ * (P.w (x) * Real.sin (t) ^ 2) := by
      rw [prufer_one]
      ring
    linarith
  have hrange : ∀ t ∈ Icc (ε') (Real.pi - ε'), s₀ ≤ Real.sin (t) ^ 2 :=
    fun t ht => sin_sq_le_sin_sq (hε') (by linarith) (ht)
  refine ⟨ℓ, fun φ hφa hφ => ?_⟩
  have ha_mem : P.a ∈ s := left_mem_Icc.2 (hab.le)
  -- `φ ≤ π - ε'` on `[a, b]`.
  have hA := le_of_prufer_neg (hφ) (ha_mem) (c := Real.pi - ε') (by linarith)
    (fun x hx => (key (x) (hx) (_) (hrange (_) ⟨by linarith, le_rfl⟩)).trans_lt (by linarith))
  -- `φ ≤ ε'` somewhere on `[a, b]`.
  have hB : ∃ x₁ ∈ s, φ (x₁) ≤ ε' := by
    by_contra hc
    push Not at hc
    have := le_add_mul_of_prufer (hφ) (fun x hx => key (x) (hx) (_)
      (hrange (_) ⟨(hc (x) (hx)).le, hA (x) (hx)⟩))
    have hML : -M * L = -Real.pi := by
      simp only [hM_def]
      field_simp
    rw [← hL_def, hML] at this
    linarith [hc (P.b) (right_mem_Icc.2 (hab.le))]
  -- `φ ≤ ε'` after that point.
  obtain ⟨x₁, hx₁, h₁⟩ := hB
  have hC := le_of_prufer_neg (hφ) (hx₁) (h₁)
    (fun x hx => (key (x) (hx) (_) (hrange (_) ⟨le_rfl, by linarith⟩)).trans_lt (by linarith))
  linarith [hC (P.b) ⟨hx₁.2, le_rfl⟩]

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
