module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Gronwall

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Infinitely many eigenvalues

A Sturm-Liouville problem has eigenvalues beyond any bound, so infinitely many
(`eigenvalueSet_infinite`). The proof uses the modified Prüfer transformation: for a scale
`σ > 0`, the angle `φ` solves

* `φ' = σ cos² φ / p + (q + ℓ w) / σ sin² φ` (`prufer`),

which exists on `[a, b]` by Picard–Lindelöf, since the right side is bounded and Lipschitz in `φ`
(`exists_prufer_angle`). With `ρ = exp ∫ₐˣ (σ / p - (q + ℓ w) / σ) sin φ cos φ`, the functions
`u = ρ sin φ`, `v = σ ρ cos φ` form a solution pair (`exists_isSolutionPair_of_prufer`), so `ℓ`
is an eigenvalue when the angle meets the boundary conditions at both ends
(`mem_eigenvalueSet_of_prufer`). With `σ = √ℓ`:

* the initial angle `pruferInit` meets the boundary condition at `a` and depends continuously on
  `ℓ`;
* the angle `φ_ℓ(b)` depends continuously on `ℓ` (`abs_sub_le_of_prufer`, Gronwall);
* `φ_ℓ' ≥ c₀ √ℓ - q₁`, so `φ_ℓ(b) → ∞` (`sqrt_sub_le_prufer`, `add_mul_le_of_prufer`).

So `φ_ℓ(b)` passes through two consecutive multiples of `π` beyond any bound, where
`α₂ p(b) sin φ + β₂ σ cos φ` has opposite signs (or vanishes if `β₂ = 0`), and the intermediate
value theorem gives an eigenvalue.
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

/-- The right side of the modified Prüfer equation with scale `σ` and parameter `ℓ`:
`σ cos² φ / p + (q + ℓ w) / σ sin² φ`. -/
noncomputable def prufer (P : Problem) (σ ℓ x φ : ℝ) : ℝ :=
  σ * Real.cos (φ) ^ 2 / P.L.p (x) + (P.L.q (x) + ℓ * P.w (x)) / σ * Real.sin (φ) ^ 2

/-- The initial Prüfer angle for the scale `σ`: an angle `θ` with
`α₁ p(a) sin θ + β₁ σ cos θ = 0`. -/
noncomputable def pruferInit (P : Problem) (σ : ℝ) : ℝ :=
  if P.Ba.α * P.L.p (P.a) = 0 then Real.pi / 2
  else Real.arctan (-(P.Ba.β * σ) / (P.Ba.α * P.L.p (P.a)))

variable {P : Problem}

/-- The initial angle meets the boundary condition at `a`. -/
theorem pruferInit_spec (P : Problem) (σ : ℝ) :
    P.Ba.α * P.L.p (P.a) * Real.sin (pruferInit (P) (σ)) +
      P.Ba.β * (σ * Real.cos (pruferInit (P) (σ))) = 0 := by
  by_cases h : P.Ba.α * P.L.p (P.a) = 0
  · simp [pruferInit, h]
  · simp only [pruferInit, h, ↓reduceIte]
    generalize P.Ba.α * P.L.p (P.a) = A at h ⊢
    have hc := Real.cos_arctan_pos (-(P.Ba.β * σ) / A)
    have ht := Real.tan_arctan (-(P.Ba.β * σ) / A)
    rw [Real.tan_eq_sin_div_cos, div_eq_iff (hc.ne')] at ht
    rw [ht]
    field_simp
    ring

/-- The initial angle is at least `-π / 2`. -/
theorem neg_pi_div_two_le_pruferInit (P : Problem) (σ : ℝ) :
    -(Real.pi / 2) ≤ pruferInit (P) (σ) := by
  by_cases h : P.Ba.α * P.L.p (P.a) = 0
  · simp only [pruferInit, h, ↓reduceIte]
    linarith [Real.pi_pos]
  · simp only [pruferInit, h, ↓reduceIte]
    exact (Real.neg_pi_div_two_lt_arctan (_)).le

/-- The initial angle depends continuously on the scale. -/
theorem continuous_pruferInit (P : Problem) : Continuous (pruferInit (P)) := by
  by_cases h : P.Ba.α * P.L.p (P.a) = 0
  · have e : pruferInit (P) = fun _ => Real.pi / 2 := funext (fun σ => by simp [pruferInit, h])
    rw [e]
    exact continuous_const
  · have e : pruferInit (P) = fun σ => Real.arctan (-(P.Ba.β * σ) / (P.Ba.α * P.L.p (P.a))) :=
      funext (fun σ => by simp [pruferInit, h])
    rw [e]
    exact Real.continuous_arctan.comp (((continuous_const.mul (continuous_id)).neg).div_const (_))

/-- `prufer` written as `(σ / p) cos² φ + ((q + ℓ w) / σ) sin² φ`. -/
theorem prufer_eq (P : Problem) (σ ℓ x φ : ℝ) : prufer (P) (σ) (ℓ) (x) (φ) =
    σ / P.L.p (x) * Real.cos (φ) ^ 2 + (P.L.q (x) + ℓ * P.w (x)) / σ * Real.sin (φ) ^ 2 := by
  simp only [prufer]
  ring

/-- `|σ / p| ≤ σ / p₀` and `|(q + ℓ w) / σ| ≤ Q / σ` for `p ≥ p₀ > 0`, `|q + ℓ w| ≤ Q`. -/
theorem abs_prufer_coeff_le {σ ℓ p₀ Q x : ℝ} (hσ : 0 < σ) (hp₀ : 0 < p₀)
    (hp : p₀ ≤ P.L.p (x)) (hQ : |P.L.q (x) + ℓ * P.w (x)| ≤ Q) :
    |σ / P.L.p (x)| ≤ σ / p₀ ∧ |(P.L.q (x) + ℓ * P.w (x)) / σ| ≤ Q / σ := by
  constructor
  · rw [abs_of_pos (div_pos (hσ) (hp₀.trans_le (hp)))]
    exact div_le_div_of_nonneg_left (hσ.le) (hp₀) (hp)
  · rw [abs_div, abs_of_pos (hσ)]
    exact div_le_div_of_nonneg_right (hQ) (hσ.le)

/-- The Prüfer right side is bounded: `|prufer| ≤ σ / p₀ + Q / σ`. -/
theorem abs_prufer_le {σ ℓ p₀ Q x : ℝ} (hσ : 0 < σ) (hp₀ : 0 < p₀) (hp : p₀ ≤ P.L.p (x))
    (hQ : |P.L.q (x) + ℓ * P.w (x)| ≤ Q) (φ : ℝ) :
    |prufer (P) (σ) (ℓ) (x) (φ)| ≤ σ / p₀ + Q / σ := by
  obtain ⟨h1, h2⟩ := abs_prufer_coeff_le (hσ) (hp₀) (hp) (hQ)
  rw [prufer_eq]
  have hc2 := Real.cos_sq_le_one (φ)
  have hs2 := Real.sin_sq_le_one (φ)
  calc _ ≤ |σ / P.L.p (x) * Real.cos (φ) ^ 2| +
        |(P.L.q (x) + ℓ * P.w (x)) / σ * Real.sin (φ) ^ 2| := abs_add_le (_) (_)
    _ ≤ σ / p₀ * 1 + Q / σ * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos (φ))),
        abs_of_nonneg (sq_nonneg (Real.sin (φ)))]
      exact add_le_add (mul_le_mul (h1) (hc2) (sq_nonneg (_)) ((abs_nonneg (_)).trans (h1)))
        (mul_le_mul (h2) (hs2) (sq_nonneg (_)) ((abs_nonneg (_)).trans (h2)))
    _ = σ / p₀ + Q / σ := by ring

/-- The Prüfer right side is Lipschitz in `φ` with constant `2 (σ / p₀ + Q / σ)`. -/
theorem abs_prufer_sub_le {σ ℓ p₀ Q x : ℝ} (hσ : 0 < σ) (hp₀ : 0 < p₀) (hp : p₀ ≤ P.L.p (x))
    (hQ : |P.L.q (x) + ℓ * P.w (x)| ≤ Q) (φ₁ φ₂ : ℝ) :
    |prufer (P) (σ) (ℓ) (x) (φ₁) - prufer (P) (σ) (ℓ) (x) (φ₂)| ≤
      2 * (σ / p₀ + Q / σ) * |φ₁ - φ₂| := by
  obtain ⟨h1, h2⟩ := abs_prufer_coeff_le (hσ) (hp₀) (hp) (hQ)
  have e : prufer (P) (σ) (ℓ) (x) (φ₁) - prufer (P) (σ) (ℓ) (x) (φ₂) =
      (Real.cos (φ₁) - Real.cos (φ₂)) * (Real.cos (φ₁) + Real.cos (φ₂)) *
      (σ / P.L.p (x) - (P.L.q (x) + ℓ * P.w (x)) / σ) := by
    simp only [prufer]
    rw [Real.sin_sq, Real.sin_sq]
    ring
  rw [e, abs_mul, abs_mul]
  have h3 : |Real.cos (φ₁) + Real.cos (φ₂)| ≤ 2 := (abs_add_le (_) (_)).trans (by
    linarith [Real.abs_cos_le_one (φ₁), Real.abs_cos_le_one (φ₂)])
  have h4 : |σ / P.L.p (x) - (P.L.q (x) + ℓ * P.w (x)) / σ| ≤ σ / p₀ + Q / σ :=
    (abs_sub (_) (_)).trans (add_le_add (h1) (h2))
  calc _ ≤ |φ₁ - φ₂| * 2 * (σ / p₀ + Q / σ) :=
        mul_le_mul (mul_le_mul (Real.abs_cos_sub_cos_le (φ₁) (φ₂)) (h3) (abs_nonneg (_))
          (abs_nonneg (_))) (h4) (abs_nonneg (_)) (mul_nonneg (abs_nonneg (_)) (zero_le_two))
    _ = 2 * (σ / p₀ + Q / σ) * |φ₁ - φ₂| := by ring

/-- The Prüfer right side depends on the parameters continuously, uniformly in `x` and `φ`:
`|prufer σ₁ ℓ₁ - prufer σ₂ ℓ₂| ≤ |σ₁ - σ₂| / p₀ + q₁ |1/σ₁ - 1/σ₂| + w₁ |ℓ₁/σ₁ - ℓ₂/σ₂|`. -/
theorem abs_prufer_sub_prufer_le {σ₁ σ₂ ℓ₁ ℓ₂ p₀ q₁ w₁ x : ℝ}
    (hx : x ∈ Icc (P.a) (P.b)) (hp₀ : 0 < p₀) (hp : p₀ ≤ P.L.p (x)) (hq : |P.L.q (x)| ≤ q₁)
    (hw : P.w (x) ≤ w₁) (φ : ℝ) :
    |prufer (P) (σ₁) (ℓ₁) (x) (φ) - prufer (P) (σ₂) (ℓ₂) (x) (φ)| ≤
      |σ₁ - σ₂| / p₀ + q₁ * |1 / σ₁ - 1 / σ₂| + w₁ * |ℓ₁ / σ₁ - ℓ₂ / σ₂| := by
  have e : prufer (P) (σ₁) (ℓ₁) (x) (φ) - prufer (P) (σ₂) (ℓ₂) (x) (φ) =
      (σ₁ - σ₂) / P.L.p (x) * Real.cos (φ) ^ 2 +
      (P.L.q (x) * (1 / σ₁ - 1 / σ₂) + P.w (x) * (ℓ₁ / σ₁ - ℓ₂ / σ₂)) * Real.sin (φ) ^ 2 := by
    simp only [prufer]
    ring
  rw [e]
  have hpx := hp₀.trans_le (hp)
  have hwx := P.assumptions.w_pos (x) (hx)
  have e1 : |(σ₁ - σ₂) / P.L.p (x) * Real.cos (φ) ^ 2| ≤ |σ₁ - σ₂| / p₀ := by
    rw [abs_mul, abs_div, abs_of_pos (hpx), abs_of_nonneg (sq_nonneg (Real.cos (φ)))]
    calc |σ₁ - σ₂| / P.L.p (x) * Real.cos (φ) ^ 2 ≤ |σ₁ - σ₂| / P.L.p (x) * 1 :=
          mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (φ)) (div_nonneg (abs_nonneg (_))
            (hpx.le))
      _ ≤ |σ₁ - σ₂| / p₀ := by
          rw [mul_one]
          exact div_le_div_of_nonneg_left (abs_nonneg (_)) (hp₀) (hp)
  have e2 : |(P.L.q (x) * (1 / σ₁ - 1 / σ₂) + P.w (x) * (ℓ₁ / σ₁ - ℓ₂ / σ₂)) *
      Real.sin (φ) ^ 2| ≤ q₁ * |1 / σ₁ - 1 / σ₂| + w₁ * |ℓ₁ / σ₁ - ℓ₂ / σ₂| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (φ)))]
    refine (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (φ)) (abs_nonneg (_))).trans (?_)
    rw [mul_one]
    refine (abs_add_le (_) (_)).trans (add_le_add (?_) (?_))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hq) (abs_nonneg (_))
    · rw [abs_mul, abs_of_pos (hwx)]
      exact mul_le_mul_of_nonneg_right (hw) (abs_nonneg (_))
  calc _ ≤ _ := abs_add_le (_) (_)
    _ ≤ _ := add_le_add (e1) (e2)
    _ = _ := by ring

/-- The Prüfer right side is continuous in `x` on `[a, b]`. -/
theorem continuousOn_prufer (P : Problem) (σ ℓ φ : ℝ) :
    ContinuousOn (fun x => prufer (P) (σ) (ℓ) (x) (φ)) (Icc (P.a) (P.b)) :=
  ((continuousOn_const).div (P.assumptions.p_contDiffOn.continuousOn)
    (fun x hx => (P.assumptions.p_pos (x) (hx)).ne')).add
    (((continuousOn_q_add_mul_w (P) (ℓ)).div_const (_)).mul (continuousOn_const))

/-- The Prüfer right side along a continuous angle is continuous on `[a, b]`. -/
theorem continuousOn_prufer_comp (P : Problem) (σ ℓ : ℝ) {φ : ℝ → ℝ}
    (hφ : ContinuousOn (φ) (Icc (P.a) (P.b))) :
    ContinuousOn (fun x => prufer (P) (σ) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) :=
  (((continuousOn_const.mul ((Real.continuous_cos.comp_continuousOn (hφ)).pow (2))).div
    (P.assumptions.p_contDiffOn.continuousOn)
    (fun x hx => (P.assumptions.p_pos (x) (hx)).ne'))).add
    (((continuousOn_q_add_mul_w (P) (ℓ)).div_const (_)).mul
      ((Real.continuous_sin.comp_continuousOn (hφ)).pow (2)))

/-- Picard–Lindelöf: for `σ > 0`, the Prüfer angle with any initial value exists on `[a, b]`. -/
theorem exists_prufer_angle {σ : ℝ} (hσ : 0 < σ) (ℓ θ₀ : ℝ) : ∃ φ : ℝ → ℝ, φ (P.a) = θ₀ ∧
    ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (σ) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) (x) := by
  have hab := P.a_lt_b
  obtain ⟨p₀, p₁, w₀, w₁, q₁, hp₀, -, -, hbd⟩ := exists_coeff_bounds (P)
  have hQ := abs_q_add_mul_w_le (P := P) (M := |ℓ|) (fun x hx => (hbd (x) (hx)).2.2.2.2)
    (fun x hx => (hbd (x) (hx)).2.2.2.1) (le_rfl)
  set Lb := σ / p₀ + (q₁ + |ℓ| * w₁) / σ with hLb_def
  have hQ0 : 0 ≤ q₁ + |ℓ| * w₁ := (abs_nonneg (_)).trans (hQ (P.a) (left_mem_Icc.2 (hab.le)))
  have hL0 : 0 ≤ Lb := add_nonneg (div_nonneg (hσ.le) (hp₀.le)) (div_nonneg (hQ0) (hσ.le))
  have hPL : IsPicardLindelof (prufer (P) (σ) (ℓ)) (tmin := P.a) (tmax := P.b)
      ⟨P.a, left_mem_Icc.2 (hab.le)⟩ (θ₀)
      ⟨Lb * (P.b - P.a), mul_nonneg (hL0) ((sub_pos.2 (hab)).le)⟩ (0) ⟨Lb, hL0⟩
      ⟨2 * Lb, mul_nonneg (zero_le_two) (hL0)⟩ := by
    refine ⟨fun x hx => ?_, fun φ _ => continuousOn_prufer (P) (σ) (ℓ) (φ),
      fun x hx φ _ => ?_, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul (fun φ₁ φ₂ => ?_)).lipschitzOnWith
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_prufer_sub_le (hσ) (hp₀) ((hbd (x) (hx)).1) (hQ (x) (hx)) (φ₁) (φ₂)
    · rw [Real.norm_eq_abs]
      exact abs_prufer_le (hσ) (hp₀) ((hbd (x) (hx)).1) (hQ (x) (hx)) (φ)
    · change Lb * max (P.b - P.a) (P.a - P.a) ≤ Lb * (P.b - P.a) - ((0 : NNReal) : ℝ)
      rw [NNReal.coe_zero, sub_zero, sub_self, max_eq_left ((sub_pos.2 (hab)).le)]
  obtain ⟨φ, hφa, hφ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨φ, hφa, hφ⟩

/-- From a Prüfer angle `φ` back to a solution pair: with
`ρ = exp ∫ₐˣ (σ / p - (q + ℓ w) / σ) sin φ cos φ`, the pair `u = ρ sin φ`, `v = σ ρ cos φ` solves
`u' = v / p`, `v' = -(q + ℓ w) u`, `ρ(a) = 1` and `ρ > 0`. -/
theorem exists_isSolutionPair_of_prufer {σ ℓ : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (σ) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) (x)) :
    ∃ ρ : ℝ → ℝ, ρ (P.a) = 1 ∧ (∀ x, 0 < ρ (x)) ∧
      IsSolutionPair (P) (ℓ) (fun x => ρ (x) * Real.sin (φ (x)))
      (fun x => σ * (ρ (x) * Real.cos (φ (x)))) := by
  have hab := P.a_lt_b
  set s := Icc (P.a) (P.b) with hs_def
  have hφc : ContinuousOn (φ) (s) := fun x hx => (hφ (x) (hx)).continuousWithinAt
  -- The integrand, extended continuously to `ℝ` by projecting onto `[a, b]`.
  set R := fun x => (σ / P.L.p (x) - (P.L.q (x) + ℓ * P.w (x)) / σ) *
    Real.sin (φ (x)) * Real.cos (φ (x)) with hR_def
  have hRc : ContinuousOn (R) (s) :=
    ((((continuousOn_const).div (P.assumptions.p_contDiffOn.continuousOn)
      (fun x hx => (P.assumptions.p_pos (x) (hx)).ne')).sub
      ((continuousOn_q_add_mul_w (P) (ℓ)).div_const (_))).mul
      (Real.continuous_sin.comp_continuousOn (hφc))).mul
      (Real.continuous_cos.comp_continuousOn (hφc))
  set pr : ℝ → ℝ := fun x => (projIcc (P.a) (P.b) (hab.le) (x) : ℝ) with hpr_def
  have hpr : Continuous (pr) := continuous_subtype_val.comp (continuous_projIcc)
  have hpr_eq : ∀ x ∈ s, pr (x) = x := fun x hx => by
    simp only [hpr_def, projIcc_of_mem (hab.le) (hx)]
  set ρ : ℝ → ℝ := fun x => Real.exp (∫ t in (P.a)..x, R (pr (t))) with hρ_def
  have hρ : ∀ x ∈ s, HasDerivWithinAt (ρ) (R (x) * ρ (x)) (s) (x) := fun x hx => by
    have hc : Continuous (fun t => R (pr (t))) :=
      (hRc).comp_continuous (hpr) (fun x => (projIcc (P.a) (P.b) (hab.le) (x)).2)
    have := ((hc.integral_hasStrictDerivAt (P.a) (x)).hasDerivAt).exp
    rw [hpr_eq (x) (hx)] at this
    exact (this.congr_deriv (mul_comm (_) (_))).hasDerivWithinAt
  refine ⟨ρ, by simp [hρ_def], fun x => Real.exp_pos (_), fun x hx => ⟨?_, ?_⟩⟩
  · have hs := Real.sin_sq_add_cos_sq (φ (x))
    refine ((hρ (x) (hx)).mul ((hφ (x) (hx)).sin)).congr_deriv (?_)
    simp only [prufer, hR_def]
    linear_combination (ρ (x) * Real.cos (φ (x)) * σ / P.L.p (x)) * hs
  · have hs := Real.sin_sq_add_cos_sq (φ (x))
    have hσσ : σ * σ⁻¹ = 1 := mul_inv_cancel₀ (hσ.ne')
    refine (((hρ (x) (hx)).mul ((hφ (x) (hx)).cos)).const_mul (σ)).congr_deriv (?_)
    simp only [prufer, hR_def]
    linear_combination (-((P.L.q (x) + ℓ * P.w (x)) * ρ (x) * Real.sin (φ (x)))) * hσσ +
      (-((P.L.q (x) + ℓ * P.w (x)) * ρ (x) * Real.sin (φ (x)) * σ * σ⁻¹)) * hs

/-- A Prüfer angle meeting the boundary conditions at both ends,
`α₁ p(a) sin φ(a) + β₁ σ cos φ(a) = 0` and `α₂ p(b) sin φ(b) + β₂ σ cos φ(b) = 0`, gives an
eigenvalue `ℓ`. -/
theorem mem_eigenvalueSet_of_prufer {σ ℓ : ℝ} (hσ : 0 < σ) {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (σ) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) (x))
    (ha : P.Ba.α * P.L.p (P.a) * Real.sin (φ (P.a)) + P.Ba.β * (σ * Real.cos (φ (P.a))) = 0)
    (hb : P.Bb.α * P.L.p (P.b) * Real.sin (φ (P.b)) + P.Bb.β * (σ * Real.cos (φ (P.b))) = 0) :
    ℓ ∈ eigenvalueSet (P) := by
  obtain ⟨ρ, hρa, -, h⟩ := exists_isSolutionPair_of_prufer (hσ) (hφ)
  refine mem_eigenvalueSet_of_isSolutionPair (h) (?_) (?_) (?_)
  · change P.Ba.α * P.L.p (P.a) * (ρ (P.a) * Real.sin (φ (P.a))) +
      P.Ba.β * (σ * (ρ (P.a) * Real.cos (φ (P.a)))) = 0
    rw [hρa]
    linear_combination ha
  · change P.Bb.α * P.L.p (P.b) * (ρ (P.b) * Real.sin (φ (P.b))) +
      P.Bb.β * (σ * (ρ (P.b) * Real.cos (φ (P.b)))) = 0
    linear_combination (ρ (P.b)) * hb
  · simp only [hρa, one_mul]
    by_contra hc
    push Not at hc
    have := Real.sin_sq_add_cos_sq (φ (P.a))
    rw [hc.1, (mul_eq_zero.1 (hc.2)).resolve_left (hσ.ne')] at this
    norm_num at this

/-- Continuous dependence of the Prüfer angle on the parameters (Gronwall): for Prüfer angles
`φ₁` (scale `σ₁`, parameter `ℓ₁`) and `φ₂` (scale `σ₂`, parameter `ℓ₂`),
`|φ₁(b) - φ₂(b)| ≤ δ e^{K (b - a)} + ε / K (e^{K (b - a)} - 1)`, where `δ = |φ₁(a) - φ₂(a)|`,
`K = 2 (σ₂ / p₀ + Q₂ / σ₂)` is the Lipschitz constant for `φ₂`, and `ε` bounds the difference of
the right sides (`abs_prufer_sub_prufer_le`). -/
theorem abs_sub_le_of_prufer {σ₁ σ₂ ℓ₁ ℓ₂ p₀ q₁ w₁ Q₂ : ℝ} (hσ₂ : 0 < σ₂) (hp₀ : 0 < p₀)
    (hp : ∀ x ∈ Icc (P.a) (P.b), p₀ ≤ P.L.p (x)) (hq : ∀ x ∈ Icc (P.a) (P.b), |P.L.q (x)| ≤ q₁)
    (hw : ∀ x ∈ Icc (P.a) (P.b), P.w (x) ≤ w₁)
    (hQ₂ : ∀ x ∈ Icc (P.a) (P.b), |P.L.q (x) + ℓ₂ * P.w (x)| ≤ Q₂) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ₁) (prufer (P) (σ₁) (ℓ₁) (x) (φ₁ (x))) (Icc (P.a) (P.b)) (x))
    (hφ₂ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ₂) (prufer (P) (σ₂) (ℓ₂) (x) (φ₂ (x))) (Icc (P.a) (P.b)) (x)) :
    |φ₁ (P.b) - φ₂ (P.b)| ≤
      |φ₁ (P.a) - φ₂ (P.a)| * Real.exp (2 * (σ₂ / p₀ + Q₂ / σ₂) * (P.b - P.a)) +
        (|σ₁ - σ₂| / p₀ + q₁ * |1 / σ₁ - 1 / σ₂| + w₁ * |ℓ₁ / σ₁ - ℓ₂ / σ₂|) /
          (2 * (σ₂ / p₀ + Q₂ / σ₂)) *
          (Real.exp (2 * (σ₂ / p₀ + Q₂ / σ₂) * (P.b - P.a)) - 1) := by
  have hab := P.a_lt_b
  set s := Icc (P.a) (P.b) with hs_def
  have hQ0 : 0 ≤ Q₂ := (abs_nonneg (_)).trans (hQ₂ (P.a) (left_mem_Icc.2 (hab.le)))
  set K := 2 * (σ₂ / p₀ + Q₂ / σ₂) with hK_def
  have hK : 0 < K := mul_pos (zero_lt_two)
    (add_pos_of_pos_of_nonneg (div_pos (hσ₂) (hp₀)) (div_nonneg (hQ0) (hσ₂.le)))
  set ε := |σ₁ - σ₂| / p₀ + q₁ * |1 / σ₁ - 1 / σ₂| + w₁ * |ℓ₁ / σ₁ - ℓ₂ / σ₂| with hε_def
  have hd : ∀ x ∈ s, HasDerivWithinAt (fun x => φ₁ (x) - φ₂ (x))
      (prufer (P) (σ₁) (ℓ₁) (x) (φ₁ (x)) - prufer (P) (σ₂) (ℓ₂) (x) (φ₂ (x))) (s) (x) :=
    fun x hx => (hφ₁ (x) (hx)).sub (hφ₂ (x) (hx))
  have := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := fun x => φ₁ (x) - φ₂ (x))
    (f' := fun x => prufer (P) (σ₁) (ℓ₁) (x) (φ₁ (x)) - prufer (P) (σ₂) (ℓ₂) (x) (φ₂ (x)))
    (δ := |φ₁ (P.a) - φ₂ (P.a)|) (K := K) (ε := ε) (a := P.a) (b := P.b)
    (fun x hx => (hd (x) (hx)).continuousWithinAt) (hasDerivWithinAt_Ici_of_Icc (hd))
    (by rw [Real.norm_eq_abs])
    (fun x hx => by
      have hx' : x ∈ s := Ico_subset_Icc_self (hx)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      calc |prufer (P) (σ₁) (ℓ₁) (x) (φ₁ (x)) - prufer (P) (σ₂) (ℓ₂) (x) (φ₂ (x))|
          ≤ |prufer (P) (σ₂) (ℓ₂) (x) (φ₁ (x)) - prufer (P) (σ₂) (ℓ₂) (x) (φ₂ (x))| +
              |prufer (P) (σ₁) (ℓ₁) (x) (φ₁ (x)) - prufer (P) (σ₂) (ℓ₂) (x) (φ₁ (x))| := by
            rw [add_comm]
            exact abs_sub_le (_) (_) (_)
        _ ≤ K * |φ₁ (x) - φ₂ (x)| + ε :=
            add_le_add (abs_prufer_sub_le (hσ₂) (hp₀) (hp (x) (hx')) (hQ₂ (x) (hx')) (_) (_))
              (abs_prufer_sub_prufer_le (hx') (hp₀) (hp (x) (hx')) (hq (x) (hx'))
                (hw (x) (hx')) (_)))
    (P.b) (right_mem_Icc.2 (hab.le))
  rwa [Real.norm_eq_abs, gronwallBound_of_K_ne_0 (hK.ne')] at this

/-- Growth of the Prüfer angle: if `m ≤ prufer` along `φ` on `[a, b]`, then
`φ(a) + m (b - a) ≤ φ(b)`. -/
theorem add_mul_le_of_prufer {σ ℓ m : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (σ) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) (x))
    (hm : ∀ x ∈ Icc (P.a) (P.b), m ≤ prufer (P) (σ) (ℓ) (x) (φ (x))) :
    φ (P.a) + m * (P.b - P.a) ≤ φ (P.b) := by
  have hab := P.a_lt_b
  have hc := continuousOn_prufer_comp (P) (σ) (ℓ)
    (fun x hx => (hφ (x) (hx)).continuousWithinAt)
  have hint := integral_eq_sub_of_hasDerivWithinAt_Icc (hab.le) (hφ) (hc)
  have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (hab.le)
    (f := fun _ => m) (intervalIntegrable_const) ((hc).intervalIntegrable_of_Icc (hab.le)) (hm)
  rw [intervalIntegral.integral_const, smul_eq_mul, hint] at this
  linarith

/-- For `ℓ ≥ 1` and the scale `σ = √ℓ`, the Prüfer right side is at least `c₀ √ℓ - q₁` with
`c₀ = min (1 / p₁) w₀`, when `p ≤ p₁`, `w ≥ w₀` and `|q| ≤ q₁`: both coefficients
`σ / p ≥ √ℓ / p₁` and `(q + ℓ w) / σ ≥ √ℓ w₀ - q₁ / √ℓ` are at least `c₀ √ℓ - q₁`. -/
theorem sqrt_sub_le_prufer {ℓ p₁ w₀ q₁ x : ℝ} (hℓ : 1 ≤ ℓ) (hx : x ∈ Icc (P.a) (P.b))
    (hp₁ : 0 < p₁) (hp : P.L.p (x) ≤ p₁) (hw : w₀ ≤ P.w (x)) (hq : |P.L.q (x)| ≤ q₁) (φ : ℝ) :
    min (1 / p₁) (w₀) * Real.sqrt (ℓ) - q₁ ≤ prufer (P) (Real.sqrt (ℓ)) (ℓ) (x) (φ) := by
  have hpx := P.assumptions.p_pos (x) (hx)
  have hsq1 : 1 ≤ Real.sqrt (ℓ) := Real.one_le_sqrt.2 (hℓ)
  have hsq2 : Real.sqrt (ℓ) ^ 2 = ℓ := Real.sq_sqrt ((zero_le_one).trans (hℓ))
  have hσ : 0 < Real.sqrt (ℓ) := zero_lt_one.trans_le (hsq1)
  have hq₁ : 0 ≤ q₁ := (abs_nonneg (_)).trans (hq)
  set m := min (1 / p₁) (w₀) * Real.sqrt (ℓ) - q₁ with hm_def
  have h1 : m ≤ Real.sqrt (ℓ) / P.L.p (x) := by
    rw [le_div_iff₀ (hpx)]
    have : min (1 / p₁) (w₀) * P.L.p (x) ≤ 1 := by
      have := mul_le_mul (min_le_left (1 / p₁) (w₀)) (hp) (hpx.le) ((one_div_pos.2 (hp₁)).le)
      rwa [one_div_mul_cancel (hp₁.ne')] at this
    nlinarith
  have h2 : m ≤ (P.L.q (x) + ℓ * P.w (x)) / Real.sqrt (ℓ) := by
    rw [le_div_iff₀ (hσ)]
    have e : m * Real.sqrt (ℓ) = min (1 / p₁) (w₀) * ℓ - q₁ * Real.sqrt (ℓ) := by
      rw [hm_def, sub_mul, mul_assoc, ← sq, hsq2]
    have hq' := (abs_le.1 (hq)).1
    have h3 : q₁ ≤ q₁ * Real.sqrt (ℓ) := le_mul_of_one_le_right (hq₁) (hsq1)
    have h4 : ℓ * min (1 / p₁) (w₀) ≤ ℓ * P.w (x) :=
      mul_le_mul_of_nonneg_left ((min_le_right (1 / p₁) (w₀)).trans (hw))
        ((zero_le_one).trans (hℓ))
    rw [e]
    linarith
  rw [prufer_eq]
  have hm1 : m = m * Real.sin (φ) ^ 2 + m * Real.cos (φ) ^ 2 := by
    rw [← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  have := mul_le_mul_of_nonneg_right (h1) (sq_nonneg (Real.cos (φ)))
  have := mul_le_mul_of_nonneg_right (h2) (sq_nonneg (Real.sin (φ)))
  linarith

/-- There are eigenvalues beyond any bound, so infinitely many. With `σ(ℓ) = √(max ℓ 1)` and the
Prüfer angle `Φ ℓ` from `pruferInit`, `ℓ ↦ Φ ℓ b` is continuous (`abs_sub_le_of_prufer`) and
grows like `√ℓ` (`sqrt_sub_le_prufer`). Beyond any `N` it passes through two consecutive multiples
`k π`, `(k + 1) π`, where `g = α₂ p(b) sin Φ + β₂ σ cos Φ` vanishes (if `β₂ = 0`) or has opposite
signs, and the intermediate value theorem gives a zero of `g`, an eigenvalue
(`mem_eigenvalueSet_of_prufer`). -/
theorem eigenvalueSet_infinite (P : Problem) : (eigenvalueSet (P)).Infinite := by
  have hab := P.a_lt_b
  set s := Icc (P.a) (P.b) with hs_def
  have hb_mem : P.b ∈ s := right_mem_Icc.2 (hab.le)
  obtain ⟨p₀, p₁, w₀, w₁, q₁, hp₀, hw₀, hq₁, hbd⟩ := exists_coeff_bounds (P)
  have hp_lo : ∀ x ∈ s, p₀ ≤ P.L.p (x) := fun x hx => (hbd (x) (hx)).1
  have hp_hi : ∀ x ∈ s, P.L.p (x) ≤ p₁ := fun x hx => (hbd (x) (hx)).2.1
  have hw_lo : ∀ x ∈ s, w₀ ≤ P.w (x) := fun x hx => (hbd (x) (hx)).2.2.1
  have hw_hi : ∀ x ∈ s, P.w (x) ≤ w₁ := fun x hx => (hbd (x) (hx)).2.2.2.1
  have hq_abs : ∀ x ∈ s, |P.L.q (x)| ≤ q₁ := fun x hx => (hbd (x) (hx)).2.2.2.2
  have hp₁ : 0 < p₁ := hp₀.trans_le ((hp_lo (P.b) (hb_mem)).trans (hp_hi (P.b) (hb_mem)))
  -- The scale `σ ℓ = √(max ℓ 1)` and the Prüfer angles `Φ ℓ`.
  set σ : ℝ → ℝ := fun ℓ => Real.sqrt (max (ℓ) (1)) with hσ_def
  have hσ_pos : ∀ ℓ, 0 < σ (ℓ) := fun ℓ =>
    zero_lt_one.trans_le (Real.one_le_sqrt.2 (le_max_right (_) (_)))
  have hσ_cont : Continuous (σ) :=
    Real.continuous_sqrt.comp (continuous_id.max (continuous_const))
  have hex : ∀ ℓ, ∃ φ : ℝ → ℝ, φ (P.a) = pruferInit (P) (σ (ℓ)) ∧ ∀ x ∈ s,
      HasDerivWithinAt (φ) (prufer (P) (σ (ℓ)) (ℓ) (x) (φ (x))) (s) (x) :=
    fun ℓ => exists_prufer_angle (hσ_pos (ℓ)) (ℓ) (_)
  choose Φ hΦa hΦ using hex
  -- `ℓ ↦ Φ ℓ b` is continuous.
  have hΦb_cont : Continuous (fun ℓ => Φ (ℓ) (P.b)) := by
    rw [continuous_iff_continuousAt]
    intro ℓ
    have hQ := abs_q_add_mul_w_le (P := P) (M := |ℓ|) (hq_abs) (hw_hi) (le_rfl)
    set K := 2 * (σ (ℓ) / p₀ + (q₁ + |ℓ| * w₁) / σ (ℓ)) with hK_def
    set B : ℝ → ℝ := fun ℓ' => |Φ (ℓ') (P.a) - Φ (ℓ) (P.a)| * Real.exp (K * (P.b - P.a)) +
      (|σ (ℓ') - σ (ℓ)| / p₀ + q₁ * |1 / σ (ℓ') - 1 / σ (ℓ)| + w₁ * |ℓ' / σ (ℓ') - ℓ / σ (ℓ)|) /
        K * (Real.exp (K * (P.b - P.a)) - 1) with hB_def
    have hbound : ∀ ℓ', |Φ (ℓ') (P.b) - Φ (ℓ) (P.b)| ≤ B (ℓ') := fun ℓ' =>
      abs_sub_le_of_prufer (hσ_pos (ℓ)) (hp₀) (hp_lo) (hq_abs) (hw_hi) (hQ) (hΦ (ℓ')) (hΦ (ℓ))
    have hc : Continuous (B) := by
      have hσinv : Continuous (fun ℓ' => 1 / σ (ℓ')) :=
        continuous_const.div (hσ_cont) (fun x => (hσ_pos (x)).ne')
      have hθ : Continuous (fun ℓ' => Φ (ℓ') (P.a)) := by
        simp only [hΦa]
        exact (continuous_pruferInit (P)).comp (hσ_cont)
      have hε : Continuous (fun ℓ' => |σ (ℓ') - σ (ℓ)| / p₀ + q₁ * |1 / σ (ℓ') - 1 / σ (ℓ)| +
          w₁ * |ℓ' / σ (ℓ') - ℓ / σ (ℓ)|) :=
        ((((hσ_cont.sub (continuous_const)).abs).div_const (_)).add
          (continuous_const.mul ((hσinv.sub (continuous_const)).abs))).add
          (continuous_const.mul (((continuous_id.div (hσ_cont)
            (fun x => (hσ_pos (x)).ne')).sub (continuous_const)).abs))
      exact (((hθ.sub (continuous_const)).abs).mul (continuous_const)).add
        (((hε).div_const (_)).mul (continuous_const))
    have hlim := hc.tendsto (ℓ)
    simp only [hB_def, sub_self, abs_zero, zero_mul, zero_div, mul_zero, add_zero] at hlim
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun ℓ' => norm_nonneg (_)) (fun ℓ' => ?_) (hlim)
    rw [Real.norm_eq_abs]
    exact hbound (ℓ')
  -- Growth: `Φ ℓ b ≥ -π / 2 + (b - a) (c₀ √ℓ - q₁)` for `ℓ ≥ 1`.
  set c₀ := min (1 / p₁) (w₀) with hc₀_def
  have hc₀ : 0 < c₀ := lt_min (one_div_pos.2 (hp₁)) (hw₀)
  have hgrow : ∀ ℓ, 1 ≤ ℓ →
      -(Real.pi / 2) + (P.b - P.a) * (c₀ * Real.sqrt (ℓ) - q₁) ≤ Φ (ℓ) (P.b) := by
    intro ℓ hℓ
    have hσℓ : σ (ℓ) = Real.sqrt (ℓ) := by simp only [hσ_def, max_eq_left (hℓ)]
    have := add_mul_le_of_prufer (hΦ (ℓ)) (fun x hx => by
      rw [hσℓ]
      exact sqrt_sub_le_prufer (hℓ) (hx) (hp₁) (hp_hi (x) (hx)) (hw_lo (x) (hx))
        (hq_abs (x) (hx)) (_))
    have := neg_pi_div_two_le_pruferInit (P) (σ (ℓ))
    rw [← hΦa] at this
    nlinarith
  -- Intermediate values: beyond any `N` there is an eigenvalue.
  set g : ℝ → ℝ := fun ℓ => P.Bb.α * P.L.p (P.b) * Real.sin (Φ (ℓ) (P.b)) +
    P.Bb.β * (σ (ℓ) * Real.cos (Φ (ℓ) (P.b))) with hg_def
  have heig : ∀ ℓ, g (ℓ) = 0 → ℓ ∈ eigenvalueSet (P) := fun ℓ hg0 =>
    mem_eigenvalueSet_of_prufer (hσ_pos (ℓ)) (hΦ (ℓ))
      (by rw [hΦa]; exact pruferInit_spec (P) (σ (ℓ))) (hg0)
  refine infinite_of_not_bddAbove (fun ⟨N, hN⟩ => ?_)
  set Λ := max (N) (1) + 1 with hΛ_def
  have hΛ1 : 1 ≤ Λ := by have := le_max_right (N) (1); linarith
  have hΛN : N < Λ := by have := le_max_left (N) (1); linarith
  set X := Φ (Λ) (P.b) with hX_def
  set T := ((X + 2 * Real.pi + Real.pi / 2) / (P.b - P.a) + q₁) / c₀ with hT_def
  set Λ' := max (Λ) (T ^ 2) with hΛ'_def
  have hΛΛ' : Λ ≤ Λ' := le_max_left (_) (_)
  have hX' : X + 2 * Real.pi ≤ Φ (Λ') (P.b) := by
    have hg := hgrow (Λ') (hΛ1.trans (hΛΛ'))
    have hT : T ≤ Real.sqrt (Λ') := (le_abs_self (T)).trans (by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (le_max_right (_) (_)))
    have hL : 0 < P.b - P.a := sub_pos.2 (hab)
    have h1 : (X + 2 * Real.pi + Real.pi / 2) / (P.b - P.a) ≤ c₀ * Real.sqrt (Λ') - q₁ := by
      have := mul_le_mul_of_nonneg_left (hT) (hc₀.le)
      rw [hT_def, mul_div_cancel₀ (_) (hc₀.ne')] at this
      linarith
    rw [div_le_iff₀ (hL)] at h1
    nlinarith
  set k := ⌈X / Real.pi⌉ with hk_def
  have hk1 : X ≤ k * Real.pi := (div_le_iff₀ (Real.pi_pos)).1 (Int.le_ceil (_))
  have hk2 : (k : ℝ) * Real.pi < X + Real.pi := by
    have := Int.ceil_lt_add_one (X / Real.pi)
    have := mul_lt_mul_of_pos_right (this) (Real.pi_pos)
    rwa [add_mul, div_mul_cancel₀ (_) (Real.pi_pos.ne'), one_mul] at this
  have hIVT := intermediate_value_Icc (hΛΛ') (hΦb_cont.continuousOn)
  obtain ⟨ℓ₁, hℓ₁, e₁⟩ := hIVT (show (k : ℝ) * Real.pi ∈ Icc (X) (Φ (Λ') (P.b)) from
    ⟨hk1, by linarith [Real.pi_pos]⟩)
  obtain ⟨ℓ₂, hℓ₂, e₂⟩ := hIVT (show ((k : ℝ) + 1) * Real.pi ∈ Icc (X) (Φ (Λ') (P.b)) from
    ⟨by linarith [Real.pi_pos], by linarith⟩)
  simp only at e₁ e₂
  have hs : Real.sin (k * Real.pi) = 0 := Real.sin_int_mul_pi (k)
  have hs' : Real.sin (((k : ℝ) + 1) * Real.pi) = 0 := by
    have := Real.sin_int_mul_pi (k + 1)
    push_cast at this
    exact this
  have hc' : Real.cos (((k : ℝ) + 1) * Real.pi) = -Real.cos (k * Real.pi) := by
    rw [add_mul, one_mul, Real.cos_add_pi]
  have hc2 : Real.cos (k * Real.pi) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (k * Real.pi)
    rw [hs] at this
    linarith
  have hfar : ∀ ℓ ∈ Icc (Λ) (Λ'), ℓ ∈ eigenvalueSet (P) → False :=
    fun ℓ hℓ he => absurd ((hN (he)).trans_lt (hΛN)) (not_lt.2 (hℓ.1))
  rcases eq_or_ne (P.Bb.β) (0) with hβ | hβ
  · refine hfar (ℓ₁) (hℓ₁) (heig (ℓ₁) (?_))
    simp only [hg_def, e₁, hs, hβ]
    ring
  · have hneg : g (ℓ₁) * g (ℓ₂) < 0 := by
      have key : g (ℓ₁) * g (ℓ₂) = -(P.Bb.β ^ 2 * (σ (ℓ₁) * σ (ℓ₂))) := by
        simp only [hg_def, e₁, e₂, hs, hs', hc']
        linear_combination (-(P.Bb.β ^ 2 * (σ (ℓ₁) * σ (ℓ₂)))) * hc2
      have hβ2 : 0 < P.Bb.β ^ 2 := by positivity
      rw [key]
      linarith [mul_pos (hβ2) (mul_pos (hσ_pos (ℓ₁)) (hσ_pos (ℓ₂)))]
    have hg_cont : Continuous (g) :=
      (continuous_const.mul (Real.continuous_sin.comp (hΦb_cont))).add
        (continuous_const.mul ((hσ_cont).mul (Real.continuous_cos.comp (hΦb_cont))))
    have h0 : (0 : ℝ) ∈ uIcc (g (ℓ₁)) (g (ℓ₂)) := by
      rcases mul_neg_iff.1 (hneg) with h | h
      · exact mem_uIcc.2 (Or.inr ⟨h.2.le, h.1.le⟩)
      · exact mem_uIcc.2 (Or.inl ⟨h.1.le, h.2.le⟩)
    obtain ⟨ℓ, hℓ, e⟩ := intermediate_value_uIcc (hg_cont.continuousOn) (h0)
    exact hfar (ℓ) (uIcc_subset_Icc (hℓ₁) (hℓ₂) (hℓ)) (heig (ℓ) (e))

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
