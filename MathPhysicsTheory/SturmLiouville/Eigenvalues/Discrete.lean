module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Gronwall
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Nonneg

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Discreteness of the eigenvalues

Below any bound `M` a Sturm-Liouville problem has only finitely many eigenvalues
(`finite_eigenvalueSet_inter_Iic`). The proof:

* every eigenvalue has a solution pair with the boundary conditions and the fixed initial values
  `u(a) = β₁`, `v(a) = -α₁ p(a)` (`exists_isSolutionPair_normalized`);
* solution pairs for different eigenvalues are orthogonal: `∫ₐᵇ w u₁ u₂ = 0`
  (`IsSolutionPair.integral_mul_eq_zero`, Green's identity);
* for `0 ≤ μ ≤ M`, `∫ₐᵇ w u²` of a normalized pair is bounded below by a constant independent of
  `μ` (`IsSolutionPair.integral_w_sq_ge`, from the Gronwall bound from below and the Rayleigh
  inequality);
* if there were infinitely many eigenvalues in `[0, M]`, two of them, `μ₁ ≠ μ₂`, would be
  arbitrarily close (pigeonhole). Then `∫ₐᵇ w u₁² = ∫ₐᵇ w u₁ (u₁ - u₂) = O(|μ₁ - μ₂|)` by
  orthogonality and continuous dependence on `μ` (`IsSolutionPair.abs_sub_le`), contradicting the
  lower bound.
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

variable {P : Problem}

/-- Every eigenvalue has a solution pair with the boundary conditions and the initial values
`u(a) = β₁`, `v(a) = -α₁ p(a)`. An eigenfunction `y` has `(y(a), p y'(a)) ≠ 0` (otherwise `y = 0`
by the Gronwall bound), and this vector is proportional to `(β₁, -α₁ p(a))` by the boundary
condition at `a`. -/
theorem exists_isSolutionPair_normalized {μ : ℝ} (hμ : μ ∈ eigenvalueSet (P)) :
    ∃ u v, IsSolutionPair (P) (μ) (u) (v) ∧ SatisfiesBCa (P) (u) (v) ∧ SatisfiesBCb (P) (u) (v) ∧
      u (P.a) = P.Ba.β ∧ v (P.a) = -(P.Ba.α * P.L.p (P.a)) := by
  obtain ⟨y, hsol, x₀, hx₀, hy₀⟩ := hμ
  obtain ⟨h, ha, hb⟩ := isSolutionPair_of_isSolution (hsol)
  obtain ⟨p₀, p₁, w₀, w₁, q₁, hp₀, -, -, hbd⟩ := exists_coeff_bounds (P)
  have hQ := abs_q_add_mul_w_le (P := P) (M := |μ|) (fun x hx => (hbd (x) (hx)).2.2.2.2)
    (fun x hx => (hbd (x) (hx)).2.2.2.1) (le_rfl)
  set F := fun x => P.L.p (x) * derivWithin (y) (Icc (P.a) (P.b)) (x) with hF_def
  set A := P.Ba.α * P.L.p (P.a) with hA_def
  set B := P.Ba.β with hB_def
  have ha' : A * y (P.a) + B * F (P.a) = 0 := ha
  have hE : 0 < A ^ 2 + B ^ 2 := by
    rcases bca_coeff_ne (P) with h | h
    · have := pow_pos (abs_pos.2 (h)) (2); rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 (h)) (2); rw [sq_abs] at this; positivity
  set c := (B * y (P.a) - A * F (P.a)) / (A ^ 2 + B ^ 2) with hc_def
  have hya : y (P.a) = c * B := by
    simp only [hc_def]; field_simp; linear_combination (A) * ha'
  have hFa : F (P.a) = -(c * A) := by
    simp only [hc_def]; field_simp; linear_combination (B) * ha'
  have hc : c ≠ 0 := by
    intro hc0
    have hz : ‖(y (P.a), F (P.a))‖ = 0 := by simp [hya, hFa, hc0]
    have := h.norm_le (hp₀) (fun x hx => (hbd (x) (hx)).1) (hQ) (x₀) (hx₀)
    rw [hz, zero_mul] at this
    exact hy₀ (congrArg (Prod.fst) (norm_le_zero_iff.1 (this)))
  refine ⟨fun x => y (x) / c, fun x => F (x) / c, h.div_const (c), ?_, ?_, ?_, ?_⟩
  · change A * (y (P.a) / c) + B * (F (P.a) / c) = 0
    linear_combination (c⁻¹) * ha'
  · change P.Bb.α * P.L.p (P.b) * (y (P.b) / c) + P.Bb.β * (F (P.b) / c) = 0
    have hb' : P.Bb.α * P.L.p (P.b) * y (P.b) + P.Bb.β * F (P.b) = 0 := hb
    linear_combination (c⁻¹) * hb'
  · change y (P.a) / c = B
    rw [hya]; field_simp
  · change F (P.a) / c = -A
    rw [hFa]; field_simp

/-- Orthogonality of solution pairs for different `μ₁ ≠ μ₂` (Green's identity): the Wronskian
`W = u₁ v₂ - u₂ v₁` has `W' = (μ₁ - μ₂) w u₁ u₂` and vanishes at `a` and `b` by the boundary
conditions, so `∫ₐᵇ w u₁ u₂ = 0`. -/
theorem IsSolutionPair.integral_mul_eq_zero {μ₁ μ₂ : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h₁ : IsSolutionPair (P) (μ₁) (u₁) (v₁)) (h₂ : IsSolutionPair (P) (μ₂) (u₂) (v₂))
    (ha₁ : SatisfiesBCa (P) (u₁) (v₁)) (ha₂ : SatisfiesBCa (P) (u₂) (v₂))
    (hb₁ : SatisfiesBCb (P) (u₁) (v₁)) (hb₂ : SatisfiesBCb (P) (u₂) (v₂)) (hne : μ₁ ≠ μ₂) :
    ∫ x in (P.a)..(P.b), P.w (x) * u₁ (x) * u₂ (x) = 0 := by
  have hw12 : ContinuousOn (fun x => P.w (x) * u₁ (x) * u₂ (x)) (Icc (P.a) (P.b)) :=
    ((P.assumptions.w_continuousOn).mul (h₁.continuousOn_fst)).mul (h₂.continuousOn_fst)
  have := integral_eq_sub_of_hasDerivWithinAt_Icc (P.a_lt_b.le)
    (f := fun x => u₁ (x) * v₂ (x) - u₂ (x) * v₁ (x))
    (f' := fun x => (μ₁ - μ₂) * (P.w (x) * u₁ (x) * u₂ (x))) (fun x hx => by
      have := (((h₁ (x) (hx)).1.mul ((h₂ (x) (hx)).2)).sub
        ((h₂ (x) (hx)).1.mul ((h₁ (x) (hx)).2)))
      refine this.congr_deriv (?_)
      ring) (continuousOn_const.mul (hw12))
  rw [intervalIntegral.integral_const_mul, hb₁.wronskian (hb₂), ha₁.wronskian (ha₂),
    sub_zero] at this
  exact (mul_eq_zero.1 (this)).resolve_left (sub_ne_zero.2 (hne))

/-- Lower bound for `∫ₐᵇ w u²`: if `p₀ ≤ p ≤ p₁`, `w ≥ w₀ > 0`, `|q + μ w| ≤ Q` and `μ ≤ M`, a
solution pair with the boundary conditions has
`(u(a)² + v(a)²) e^{-K (b - a)} (b - a) ≤ (1 / w₀ + p₁ M) ∫ₐᵇ w u²`, `K = 1 / p₀ + Q`. Indeed
`u² + v² ≥ (u(a)² + v(a)²) e^{-K (b - a)}`, and `u² + v² ≤ (1 / w₀ + p₁ M) w u² + p₁ R` with the
Rayleigh integrand `R`, whose integral is `≤ 0`. -/
theorem IsSolutionPair.integral_w_sq_ge {μ : ℝ} {u v : ℝ → ℝ}
    (h : IsSolutionPair (P) (μ) (u) (v)) (ha : SatisfiesBCa (P) (u) (v))
    (hb : SatisfiesBCb (P) (u) (v)) {p₀ p₁ w₀ Q M : ℝ} (hp₀ : 0 < p₀) (hw₀ : 0 < w₀)
    (hp_lo : ∀ x ∈ Icc (P.a) (P.b), p₀ ≤ P.L.p (x))
    (hp_hi : ∀ x ∈ Icc (P.a) (P.b), P.L.p (x) ≤ p₁)
    (hw_lo : ∀ x ∈ Icc (P.a) (P.b), w₀ ≤ P.w (x))
    (hQ : ∀ x ∈ Icc (P.a) (P.b), |P.L.q (x) + μ * P.w (x)| ≤ Q) (hμM : μ ≤ M) :
    (u (P.a) ^ 2 + v (P.a) ^ 2) * Real.exp (-((1 / p₀ + Q) * (P.b - P.a))) * (P.b - P.a) ≤
      (1 / w₀ + p₁ * M) * ∫ x in (P.a)..(P.b), P.w (x) * u (x) ^ 2 := by
  have hab := P.a_lt_b
  have hp₁ : 0 < p₁ := hp₀.trans_le ((hp_lo (P.a) (left_mem_Icc.2 (hab.le))).trans
    (hp_hi (P.a) (left_mem_Icc.2 (hab.le))))
  have hcu := h.continuousOn_fst
  have hcv := h.continuousOn_snd
  have hwu : ContinuousOn (fun x => P.w (x) * u (x) ^ 2) (Icc (P.a) (P.b)) :=
    (P.assumptions.w_continuousOn).mul (hcu.pow (2))
  have hRc := h.continuousOn_rayleigh
  have hR := h.integral_rayleigh_nonpos (ha) (hb)
  set C := 1 / w₀ + p₁ * M with hC_def
  have i1 : (u (P.a) ^ 2 + v (P.a) ^ 2) * Real.exp (-((1 / p₀ + Q) * (P.b - P.a))) *
      (P.b - P.a) ≤ ∫ x in (P.a)..(P.b), (u (x) ^ 2 + v (x) ^ 2) := by
    have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (hab.le)
      (f := fun _ => (u (P.a) ^ 2 + v (P.a) ^ 2) * Real.exp (-((1 / p₀ + Q) * (P.b - P.a))))
      (intervalIntegrable_const)
      (((hcu.pow (2)).add (hcv.pow (2))).intervalIntegrable_of_Icc (hab.le))
      (h.sq_add_sq_ge (hp₀) (hp_lo) (hQ))
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  have i2 : ∫ x in (P.a)..(P.b), (u (x) ^ 2 + v (x) ^ 2) ≤
      ∫ x in (P.a)..(P.b), (C * (P.w (x) * u (x) ^ 2) + p₁ * (v (x) ^ 2 / P.L.p (x) -
        P.L.q (x) * u (x) ^ 2 - μ * P.w (x) * u (x) ^ 2)) := by
    refine intervalIntegral.integral_mono_on (hab.le)
      (((hcu.pow (2)).add (hcv.pow (2))).intervalIntegrable_of_Icc (hab.le))
      (((continuousOn_const.mul (hwu)).add
        (continuousOn_const.mul (hRc))).intervalIntegrable_of_Icc (hab.le)) (fun x hx => ?_)
    have hp := P.assumptions.p_pos (x) (hx)
    have hw := P.assumptions.w_pos (x) (hx)
    have e1 : u (x) ^ 2 ≤ 1 / w₀ * (P.w (x) * u (x) ^ 2) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (hw₀)]
      nlinarith [hw_lo (x) (hx), sq_nonneg (u (x))]
    have e2 : v (x) ^ 2 ≤ p₁ * (v (x) ^ 2 / P.L.p (x)) := by
      rw [mul_div_assoc', le_div_iff₀ (hp)]
      nlinarith [hp_hi (x) (hx), sq_nonneg (v (x))]
    have e3 := mul_nonneg (hp₁.le) (mul_nonneg (neg_nonneg.2 (P.assumptions.q_nonpos (x) (hx)))
      (sq_nonneg (u (x))))
    have e4 := mul_nonneg (hp₁.le) (mul_nonneg (sub_nonneg.2 (hμM))
      (mul_nonneg (hw.le) (sq_nonneg (u (x)))))
    simp only [hC_def]
    nlinarith
  have i3 : ∫ x in (P.a)..(P.b), (C * (P.w (x) * u (x) ^ 2) + p₁ * (v (x) ^ 2 / P.L.p (x) -
        P.L.q (x) * u (x) ^ 2 - μ * P.w (x) * u (x) ^ 2)) =
      C * (∫ x in (P.a)..(P.b), P.w (x) * u (x) ^ 2) + p₁ * ∫ x in (P.a)..(P.b),
        (v (x) ^ 2 / P.L.p (x) - P.L.q (x) * u (x) ^ 2 - μ * P.w (x) * u (x) ^ 2) := by
    rw [intervalIntegral.integral_add (f := fun x => C * (P.w (x) * u (x) ^ 2))
      (g := fun x => p₁ * (v (x) ^ 2 / P.L.p (x) - P.L.q (x) * u (x) ^ 2 -
        μ * P.w (x) * u (x) ^ 2))
      ((continuousOn_const.mul (hwu)).intervalIntegrable_of_Icc (hab.le))
      ((continuousOn_const.mul (hRc)).intervalIntegrable_of_Icc (hab.le)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have := mul_nonpos_of_nonneg_of_nonpos (hp₁.le) (hR)
  linarith

/-- Discreteness: below any bound `M₀` there are only finitely many eigenvalues. Otherwise, by
pigeonhole, there are two different eigenvalues `μ₁ ≠ μ₂` in `[0, M]` with `|μ₁ - μ₂| < η`. For
their normalized solution pairs, `∫ₐᵇ w u₁²` is bounded below (`IsSolutionPair.integral_w_sq_ge`),
while by orthogonality `∫ₐᵇ w u₁² = ∫ₐᵇ w u₁ (u₁ - u₂) = O(|μ₁ - μ₂|)`
(`IsSolutionPair.abs_sub_le`); for `η` small this is a contradiction. -/
theorem finite_eigenvalueSet_inter_Iic (P : Problem) (M₀ : ℝ) :
    (eigenvalueSet (P) ∩ Iic (M₀)).Finite := by
  by_contra hinf
  have hab := P.a_lt_b
  set s := Icc (P.a) (P.b) with hs_def
  have ha_mem : P.a ∈ s := left_mem_Icc.2 (hab.le)
  obtain ⟨p₀, p₁, w₀, w₁, q₁, hp₀, hw₀, hq₁, hbd⟩ := exists_coeff_bounds (P)
  have hp_lo : ∀ x ∈ s, p₀ ≤ P.L.p (x) := fun x hx => (hbd (x) (hx)).1
  have hp_hi : ∀ x ∈ s, P.L.p (x) ≤ p₁ := fun x hx => (hbd (x) (hx)).2.1
  have hw_lo : ∀ x ∈ s, w₀ ≤ P.w (x) := fun x hx => (hbd (x) (hx)).2.2.1
  have hw_hi : ∀ x ∈ s, P.w (x) ≤ w₁ := fun x hx => (hbd (x) (hx)).2.2.2.1
  have hq_abs : ∀ x ∈ s, |P.L.q (x)| ≤ q₁ := fun x hx => (hbd (x) (hx)).2.2.2.2
  have hw₁ : 0 < w₁ := hw₀.trans_le ((hw_lo (P.a) (ha_mem)).trans (hw_hi (P.a) (ha_mem)))
  have hp₁ : 0 < p₁ := hp₀.trans_le ((hp_lo (P.a) (ha_mem)).trans (hp_hi (P.a) (ha_mem)))
  set M := max (M₀) (0) with hM_def
  have hM : 0 ≤ M := le_max_right (_) (_)
  have hT : ∀ μ ∈ eigenvalueSet (P) ∩ Iic (M₀), |μ| ≤ M ∧ μ ≤ M := fun μ hμ => by
    have h0 := eigenvalue_nonneg (hμ.1)
    have h1 : μ ≤ M := (mem_Iic.1 (hμ.2)).trans (le_max_left (_) (_))
    exact ⟨by rw [abs_of_nonneg (h0)]; exact h1, h1⟩
  -- Constants: `K = 1 / p₀ + q₁ + M w₁`, the bound `Bnd` on normalized pairs, the lower bound
  -- `E₀ e^{-K L}` on `u² + v²`, and `η`.
  set Q := q₁ + M * w₁ with hQ_def
  set k := 1 / p₀ + Q with hk_def
  have hk : 0 < k := add_pos_of_pos_of_nonneg (one_div_pos.2 (hp₀)) (by positivity)
  have hQμ : ∀ μ ∈ eigenvalueSet (P) ∩ Iic (M₀), ∀ x ∈ s, |P.L.q (x) + μ * P.w (x)| ≤ Q :=
    fun μ hμ => abs_q_add_mul_w_le (hq_abs) (hw_hi) ((hT (μ) (hμ)).1)
  set L := P.b - P.a with hL_def
  have hL : 0 < L := sub_pos.2 (hab)
  have hekL : 1 < Real.exp (k * L) := Real.one_lt_exp_iff.2 (mul_pos (hk) (hL))
  set A := P.Ba.α * P.L.p (P.a) with hA_def
  set n₀ := ‖(P.Ba.β, -A)‖ with hn₀_def
  have hn₀ : 0 < n₀ := by
    refine norm_pos_iff.2 (fun h0 => ?_)
    rcases bca_coeff_ne (P) with h | h
    · exact h (neg_eq_zero.1 (congrArg (Prod.snd) (h0)))
    · exact h (congrArg (Prod.fst) (h0))
  set Bnd := n₀ * Real.exp (k * L) with hBnd_def
  have hBnd : 0 < Bnd := mul_pos (hn₀) (Real.exp_pos (_))
  set E₀ := P.Ba.β ^ 2 + A ^ 2 with hE₀_def
  have hE₀ : 0 < E₀ := by
    rcases bca_coeff_ne (P) with h | h
    · have := pow_pos (abs_pos.2 (h)) (2); rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 (h)) (2); rw [sq_abs] at this; positivity
  set C₃ := 1 / w₀ + p₁ * M with hC₃_def
  have hC₃ : 0 < C₃ :=
    add_pos_of_pos_of_nonneg (one_div_pos.2 (hw₀)) (mul_nonneg (hp₁.le) (hM))
  set D := w₁ * Bnd / k * (Real.exp (k * L) - 1) with hD_def
  have hD : 0 < D := mul_pos (div_pos (mul_pos (hw₁) (hBnd)) (hk)) (sub_pos.2 (hekL))
  set Λ := C₃ * (w₁ * Bnd * D) with hΛ_def
  have hΛ : 0 < Λ := mul_pos (hC₃) (mul_pos (mul_pos (hw₁) (hBnd)) (hD))
  set η := E₀ * Real.exp (-(k * L)) / Λ with hη_def
  have hη : 0 < η := div_pos (mul_pos (hE₀) (Real.exp_pos (_))) (hΛ)
  -- Pigeonhole: two different eigenvalues in `[0, M]` with the same `⌊μ / η⌋`.
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hne, hfl⟩ := Infinite.exists_ne_map_eq_of_mapsTo (hinf)
    (f := fun μ => ⌊μ / η⌋) (t := Icc (0) (⌊M / η⌋))
    (fun μ hμ => ⟨Int.floor_nonneg.2 (div_nonneg (eigenvalue_nonneg (hμ.1)) (hη.le)),
      Int.floor_mono (div_le_div_of_nonneg_right ((hT (μ) (hμ)).2) (hη.le))⟩)
    (finite_Icc (_) (_))
  have hδ : |μ₁ - μ₂| < η := by
    have := Int.abs_sub_lt_one_of_floor_eq_floor (hfl)
    rwa [← sub_div, abs_div, abs_of_pos (hη), div_lt_one (hη)] at this
  obtain ⟨u₁, v₁, h₁, ha₁, hb₁, hu₁, hv₁⟩ := exists_isSolutionPair_normalized (hμ₁.1)
  obtain ⟨u₂, v₂, h₂, ha₂, hb₂, hu₂, hv₂⟩ := exists_isSolutionPair_normalized (hμ₂.1)
  -- Uniform bounds `|uᵢ| ≤ Bnd` and `|u₁ - u₂| ≤ |μ₁ - μ₂| D`.
  have hbound : ∀ μ ∈ eigenvalueSet (P) ∩ Iic (M₀), ∀ u v, IsSolutionPair (P) (μ) (u) (v) →
      u (P.a) = P.Ba.β → v (P.a) = -A → ∀ x ∈ s, |u (x)| ≤ Bnd :=
    fun μ hμ u v h hu hv x hx => by
      have := h.norm_le (hp₀) (hp_lo) (hQμ (μ) (hμ)) (x) (hx)
      rw [hu, hv] at this
      exact (norm_fst_le ((u (x), v (x)))).trans (this)
  have hB₁ := hbound (μ₁) (hμ₁) (u₁) (v₁) (h₁) (hu₁) (hv₁)
  have hB₂ := hbound (μ₂) (hμ₂) (u₂) (v₂) (h₂) (hu₂) (hv₂)
  have hd := h₁.abs_sub_le (h₂) (hp₀) (hp_lo) (hQμ (μ₁) (hμ₁)) (hw_hi) (hB₂)
    (hu₁.trans (hu₂.symm)) (hv₁.trans (hv₂.symm))
  have horth := h₁.integral_mul_eq_zero (h₂) (ha₁) (ha₂) (hb₁) (hb₂) (hne)
  -- Lower bound: `E₀ e^{-k L} L ≤ C₃ ∫ₐᵇ w u₁²`.
  have hlower := h₁.integral_w_sq_ge (ha₁) (hb₁) (hp₀) (hw₀) (hp_lo) (hp_hi) (hw_lo)
    (hQμ (μ₁) (hμ₁)) ((hT (μ₁) (hμ₁)).2)
  rw [hu₁, hv₁, neg_sq] at hlower
  -- Upper bound: `∫ₐᵇ w u₁² = ∫ₐᵇ w u₁ (u₁ - u₂) ≤ w₁ Bnd |μ₁ - μ₂| D L`.
  have hwu : ContinuousOn (fun x => P.w (x) * u₁ (x) ^ 2) (s) :=
    (P.assumptions.w_continuousOn).mul ((h₁.continuousOn_fst).pow (2))
  have hw12 : ContinuousOn (fun x => P.w (x) * u₁ (x) * u₂ (x)) (s) :=
    ((P.assumptions.w_continuousOn).mul (h₁.continuousOn_fst)).mul (h₂.continuousOn_fst)
  have hupper : ∫ x in (P.a)..(P.b), P.w (x) * u₁ (x) ^ 2 ≤ w₁ * Bnd * (|μ₁ - μ₂| * D) * L := by
    have e : ∫ x in (P.a)..(P.b), P.w (x) * u₁ (x) * (u₁ (x) - u₂ (x)) =
        (∫ x in (P.a)..(P.b), P.w (x) * u₁ (x) ^ 2) -
          ∫ x in (P.a)..(P.b), P.w (x) * u₁ (x) * u₂ (x) := by
      rw [← intervalIntegral.integral_sub ((hwu).intervalIntegrable_of_Icc (hab.le))
        ((hw12).intervalIntegrable_of_Icc (hab.le))]
      congr 1
      ext x
      ring
    rw [horth, sub_zero] at e
    rw [← e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => P.w (x) * u₁ (x) * (u₁ (x) - u₂ (x))) (C := w₁ * Bnd * (|μ₁ - μ₂| * D))
      (a := P.a) (b := P.b) (fun x hx => by
        rw [uIoc_of_le (hab.le)] at hx
        have hx' : x ∈ s := Ioc_subset_Icc_self (hx)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (P.assumptions.w_pos (x) (hx'))]
        have hDx : |u₁ (x) - u₂ (x)| ≤ |μ₁ - μ₂| * D := by
          simp only [hD_def]
          calc |u₁ (x) - u₂ (x)| ≤ _ := hd (x) (hx')
            _ = _ := by ring
        exact mul_le_mul (mul_le_mul (hw_hi (x) (hx')) (hB₁ (x) (hx')) (abs_nonneg (_))
          (hw₁.le)) (hDx) (abs_nonneg (_)) ((mul_pos (hw₁) (hBnd)).le))
    rw [abs_of_pos (hL)] at this
    exact (le_abs_self (_)).trans (this)
  -- Contradiction: `E₀ e^{-k L} L ≤ Λ |μ₁ - μ₂| L < Λ η L = E₀ e^{-k L} L`.
  have h1 : E₀ * Real.exp (-(k * L)) * L ≤ Λ * |μ₁ - μ₂| * L := by
    calc E₀ * Real.exp (-(k * L)) * L ≤ C₃ * ∫ x in (P.a)..(P.b), P.w (x) * u₁ (x) ^ 2 := hlower
      _ ≤ C₃ * (w₁ * Bnd * (|μ₁ - μ₂| * D) * L) := mul_le_mul_of_nonneg_left (hupper) (hC₃.le)
      _ = Λ * |μ₁ - μ₂| * L := by simp only [hΛ_def]; ring
  have h2 : Λ * |μ₁ - μ₂| * L < E₀ * Real.exp (-(k * L)) * L := by
    have : Λ * |μ₁ - μ₂| < E₀ * Real.exp (-(k * L)) := by
      have := mul_lt_mul_of_pos_left (hδ) (hΛ)
      rwa [hη_def, mul_div_cancel₀ (_) (hΛ.ne')] at this
    exact mul_lt_mul_of_pos_right (this) (hL)
  linarith

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
