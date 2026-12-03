module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Defs

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Solution pairs

The equation `(p y')' + q y = -μ w y` is the first-order system `u' = v / p`,
`v' = -(q + μ w) u` for `u = y` and the flux `v = p y'`. A *solution pair* `(u, v)` solves this
system on `[a, b]`, with derivatives taken within `[a, b]` (`IsSolutionPair`). The boundary
conditions, multiplied by `p`, read `α₁ p(a) u(a) + β₁ v(a) = 0` (`SatisfiesBCa`) and
`α₂ p(b) u(b) + β₂ v(b) = 0` (`SatisfiesBCb`).

Basic facts about solution pairs:

* bounds on the coefficients on `[a, b]` (`exists_coeff_bounds`);
* the fundamental theorem of calculus for derivatives within `[a, b]`
  (`integral_eq_sub_of_hasDerivWithinAt_Icc`);
* the signs of `u v` and the vanishing of the Wronskian at the endpoints under the boundary
  conditions (`SatisfiesBCa.mul_nonneg`, `SatisfiesBCb.mul_nonpos`, `SatisfiesBCa.wronskian`,
  `SatisfiesBCb.wronskian`);
* orthogonality of solution pairs with the boundary conditions for different `μ₁ ≠ μ₂`
  (`IsSolutionPair.integral_mul_eq_zero`, Green's identity);
* the passage between solutions and solution pairs (`isSolutionPair_of_isSolution`,
  `mem_eigenvalueSet_of_isSolutionPair`).
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

/-- `(u, v)` is a solution pair of `P` for `μ`: `u' = v / p` and `v' = -(q + μ w) u` on `[a, b]`,
with derivatives taken within `[a, b]`. For a solution `y`, `u = y` and `v = p y'` is the flux. -/
def IsSolutionPair (P : Problem) (μ : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (P.a) (P.b), HasDerivWithinAt (u) (v (x) / P.L.p (x)) (Icc (P.a) (P.b)) (x) ∧
    HasDerivWithinAt (v) (-(P.L.q (x) + μ * P.w (x)) * u (x)) (Icc (P.a) (P.b)) (x)

/-- The boundary condition at `a` for a solution pair: `α₁ p(a) u(a) + β₁ v(a) = 0`. -/
def SatisfiesBCa (P : Problem) (u v : ℝ → ℝ) : Prop :=
  P.Ba.α * P.L.p (P.a) * u (P.a) + P.Ba.β * v (P.a) = 0

/-- The boundary condition at `b` for a solution pair: `α₂ p(b) u(b) + β₂ v(b) = 0`. -/
def SatisfiesBCb (P : Problem) (u v : ℝ → ℝ) : Prop :=
  P.Bb.α * P.L.p (P.b) * u (P.b) + P.Bb.β * v (P.b) = 0

variable {P : Problem}

/-- Bounds on the coefficients on `[a, b]`: `p₀ ≤ p ≤ p₁`, `w₀ ≤ w ≤ w₁` and `|q| ≤ q₁`, with
`p₀, w₀ > 0`. -/
theorem exists_coeff_bounds (P : Problem) : ∃ p₀ p₁ w₀ w₁ q₁ : ℝ, 0 < p₀ ∧ 0 < w₀ ∧ 0 ≤ q₁ ∧
    ∀ x ∈ Icc (P.a) (P.b), p₀ ≤ P.L.p (x) ∧ P.L.p (x) ≤ p₁ ∧ w₀ ≤ P.w (x) ∧ P.w (x) ≤ w₁ ∧
      |P.L.q (x)| ≤ q₁ := by
  have hab := P.a_lt_b
  have hne : (Icc (P.a) (P.b)).Nonempty := nonempty_Icc.2 (hab.le)
  have hp_cont := P.assumptions.p_contDiffOn.continuousOn
  obtain ⟨xp₀, hxp₀, hp₀⟩ := isCompact_Icc.exists_isMinOn (hne) (hp_cont)
  obtain ⟨xp₁, -, hp₁⟩ := isCompact_Icc.exists_isMaxOn (hne) (hp_cont)
  obtain ⟨xw₀, hxw₀, hw₀⟩ := isCompact_Icc.exists_isMinOn (hne) (P.assumptions.w_continuousOn)
  obtain ⟨xw₁, -, hw₁⟩ := isCompact_Icc.exists_isMaxOn (hne) (P.assumptions.w_continuousOn)
  obtain ⟨q₁, hq₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (P.assumptions.q_continuousOn)
  have hq : ∀ x ∈ Icc (P.a) (P.b), |P.L.q (x)| ≤ q₁ := fun x hx => by
    simpa [Real.norm_eq_abs] using hq₁ (x) (hx)
  exact ⟨P.L.p (xp₀), P.L.p (xp₁), P.w (xw₀), P.w (xw₁), q₁, P.assumptions.p_pos (xp₀) (hxp₀),
    P.assumptions.w_pos (xw₀) (hxw₀),
    (abs_nonneg (_)).trans (hq (P.a) (left_mem_Icc.2 (hab.le))),
    fun x hx => ⟨hp₀ (hx), hp₁ (hx), hw₀ (hx), hw₁ (hx), hq (x) (hx)⟩⟩

/-- The fundamental theorem of calculus on `[a, b]`, for derivatives taken within `[a, b]`. -/
theorem integral_eq_sub_of_hasDerivWithinAt_Icc {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (a) (b), HasDerivWithinAt (f) (f' (x)) (Icc (a) (b)) (x))
    (hf' : ContinuousOn (f') (Icc (a) (b))) : ∫ x in (a)..(b), f' (x) = f (b) - f (a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hab)
    (fun x hx => (hf (x) (hx)).continuousWithinAt)
    (fun x hx => (hf (x) (Ioo_subset_Icc_self (hx))).hasDerivAt (Icc_mem_nhds (hx.1) (hx.2)))
    ((hf').intervalIntegrable_of_Icc (hab))

/-- Under `A u + B v = 0` with `(A, B) ≠ 0`, `u v` has the sign opposite to `A B`. -/
theorem sign_of_add_eq_zero {A B u v : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) (h : A * u + B * v = 0) :
    (A * B ≤ 0 → 0 ≤ u * v) ∧ (0 ≤ A * B → u * v ≤ 0) := by
  rcases eq_or_ne (B) (0) with hB | hB
  · have hu : u = 0 := by
      rw [hB, zero_mul, add_zero] at h
      exact (mul_eq_zero.1 (h)).resolve_left (hAB.resolve_right (not_not.2 (hB)))
    simp [hu]
  · have hB2 : 0 < B ^ 2 := by positivity
    have key : B ^ 2 * (u * v) = -(A * B) * u ^ 2 := by linear_combination (B * u) * h
    exact ⟨fun h' => by nlinarith [sq_nonneg (u)], fun h' => by nlinarith [sq_nonneg (u)]⟩

/-- Two vectors `(u₁, v₁)`, `(u₂, v₂)` on the line `A u + B v = 0`, `(A, B) ≠ 0`, have zero
Wronskian `u₁ v₂ - u₂ v₁`. -/
theorem wronskian_eq_zero_of_add_eq_zero {A B u₁ v₁ u₂ v₂ : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (h₁ : A * u₁ + B * v₁ = 0) (h₂ : A * u₂ + B * v₂ = 0) : u₁ * v₂ - u₂ * v₁ = 0 := by
  rcases hAB with hA | hB
  · exact (mul_eq_zero.1 (by linear_combination (v₂) * h₁ - v₁ * h₂ :
      A * (u₁ * v₂ - u₂ * v₁) = 0)).resolve_left (hA)
  · exact (mul_eq_zero.1 (by linear_combination (-u₂) * h₁ + u₁ * h₂ :
      B * (u₁ * v₂ - u₂ * v₁) = 0)).resolve_left (hB)

/-- The coefficients `(α₁ p(a), β₁)` of the boundary condition at `a` are not both zero. -/
theorem bca_coeff_ne (P : Problem) : P.Ba.α * P.L.p (P.a) ≠ 0 ∨ P.Ba.β ≠ 0 :=
  P.assumptions.Ba_ne.imp_left (fun h => mul_ne_zero (h)
    ((P.assumptions.p_pos (P.a) (left_mem_Icc.2 (P.a_lt_b.le))).ne'))

/-- The coefficients `(α₂ p(b), β₂)` of the boundary condition at `b` are not both zero. -/
theorem bcb_coeff_ne (P : Problem) : P.Bb.α * P.L.p (P.b) ≠ 0 ∨ P.Bb.β ≠ 0 :=
  P.assumptions.Bb_ne.imp_left (fun h => mul_ne_zero (h)
    ((P.assumptions.p_pos (P.b) (right_mem_Icc.2 (P.a_lt_b.le))).ne'))

/-- At `a`, the boundary condition and `α₁ β₁ ≤ 0` give `u(a) v(a) ≥ 0`. -/
theorem SatisfiesBCa.mul_nonneg {u v : ℝ → ℝ} (h : SatisfiesBCa (P) (u) (v)) :
    0 ≤ u (P.a) * v (P.a) := by
  refine (sign_of_add_eq_zero (bca_coeff_ne (P)) (h)).1 (?_)
  have := mul_nonpos_of_nonneg_of_nonpos
    ((P.assumptions.p_pos (P.a) (left_mem_Icc.2 (P.a_lt_b.le))).le) (P.assumptions.Ba_mul_nonpos)
  linarith

/-- At `b`, the boundary condition and `α₂ β₂ ≥ 0` give `u(b) v(b) ≤ 0`. -/
theorem SatisfiesBCb.mul_nonpos {u v : ℝ → ℝ} (h : SatisfiesBCb (P) (u) (v)) :
    u (P.b) * v (P.b) ≤ 0 := by
  refine (sign_of_add_eq_zero (bcb_coeff_ne (P)) (h)).2 (?_)
  have := mul_nonneg
    ((P.assumptions.p_pos (P.b) (right_mem_Icc.2 (P.a_lt_b.le))).le) (P.assumptions.Bb_mul_nonneg)
  linarith

/-- Two solution pairs with the boundary condition at `a` have zero Wronskian at `a`. -/
theorem SatisfiesBCa.wronskian {u₁ v₁ u₂ v₂ : ℝ → ℝ} (h₁ : SatisfiesBCa (P) (u₁) (v₁))
    (h₂ : SatisfiesBCa (P) (u₂) (v₂)) : u₁ (P.a) * v₂ (P.a) - u₂ (P.a) * v₁ (P.a) = 0 :=
  wronskian_eq_zero_of_add_eq_zero (bca_coeff_ne (P)) (h₁) (h₂)

/-- Two solution pairs with the boundary condition at `b` have zero Wronskian at `b`. -/
theorem SatisfiesBCb.wronskian {u₁ v₁ u₂ v₂ : ℝ → ℝ} (h₁ : SatisfiesBCb (P) (u₁) (v₁))
    (h₂ : SatisfiesBCb (P) (u₂) (v₂)) : u₁ (P.b) * v₂ (P.b) - u₂ (P.b) * v₁ (P.b) = 0 :=
  wronskian_eq_zero_of_add_eq_zero (bcb_coeff_ne (P)) (h₁) (h₂)

/-- The first component of a solution pair is continuous on `[a, b]`. -/
theorem IsSolutionPair.continuousOn_fst {μ : ℝ} {u v : ℝ → ℝ} (h : IsSolutionPair (P) (μ) (u) (v)) :
    ContinuousOn (u) (Icc (P.a) (P.b)) :=
  fun x hx => (h (x) (hx)).1.continuousWithinAt

/-- The second component of a solution pair is continuous on `[a, b]`. -/
theorem IsSolutionPair.continuousOn_snd {μ : ℝ} {u v : ℝ → ℝ} (h : IsSolutionPair (P) (μ) (u) (v)) :
    ContinuousOn (v) (Icc (P.a) (P.b)) :=
  fun x hx => (h (x) (hx)).2.continuousWithinAt

/-- The coefficient `q + μ w` is continuous on `[a, b]`. -/
theorem continuousOn_q_add_mul_w (P : Problem) (μ : ℝ) :
    ContinuousOn (fun x => P.L.q (x) + μ * P.w (x)) (Icc (P.a) (P.b)) :=
  P.assumptions.q_continuousOn.add (continuousOn_const.mul (P.assumptions.w_continuousOn))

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

/-- A bound `|q + μ w| ≤ q₁ + M w₁` from `|q| ≤ q₁`, `0 < w ≤ w₁` and `|μ| ≤ M`. -/
theorem abs_q_add_mul_w_le {q₁ w₁ M μ : ℝ} (hq : ∀ x ∈ Icc (P.a) (P.b), |P.L.q (x)| ≤ q₁)
    (hw : ∀ x ∈ Icc (P.a) (P.b), P.w (x) ≤ w₁) (hμ : |μ| ≤ M) :
    ∀ x ∈ Icc (P.a) (P.b), |P.L.q (x) + μ * P.w (x)| ≤ q₁ + M * w₁ := fun x hx => by
  have hw0 := P.assumptions.w_pos (x) (hx)
  calc |P.L.q (x) + μ * P.w (x)| ≤ |P.L.q (x)| + |μ * P.w (x)| := abs_add_le (_) (_)
    _ = |P.L.q (x)| + |μ| * P.w (x) := by rw [abs_mul, abs_of_pos (hw0)]
    _ ≤ q₁ + M * w₁ := by
        have := mul_le_mul (hμ) (hw (x) (hx)) (hw0.le) ((abs_nonneg (_)).trans (hμ))
        linarith [hq (x) (hx)]

/-- Dividing a solution pair by a constant gives a solution pair. -/
theorem IsSolutionPair.div_const {μ : ℝ} {u v : ℝ → ℝ} (h : IsSolutionPair (P) (μ) (u) (v))
    (c : ℝ) : IsSolutionPair (P) (μ) (fun x => u (x) / c) (fun x => v (x) / c) :=
  fun x hx => ⟨((h (x) (hx)).1.div_const (c)).congr_deriv (by ring),
    ((h (x) (hx)).2.div_const (c)).congr_deriv (by ring)⟩

/-- A solution `y` gives the solution pair `(y, p y')`, with the boundary conditions. -/
theorem isSolutionPair_of_isSolution {μ : ℝ} {y : ℝ → ℝ} (h : P.IsSolution (μ) (y)) :
    IsSolutionPair (P) (μ) (y) (fun x => P.L.p (x) * derivWithin (y) (Icc (P.a) (P.b)) (x)) ∧
      SatisfiesBCa (P) (y) (fun x => P.L.p (x) * derivWithin (y) (Icc (P.a) (P.b)) (x)) ∧
      SatisfiesBCb (P) (y) (fun x => P.L.p (x) * derivWithin (y) (Icc (P.a) (P.b)) (x)) := by
  obtain ⟨⟨hy, heq⟩, hBa, hBb⟩ := h
  set s := Icc (P.a) (P.b) with hs_def
  have hus : UniqueDiffOn (ℝ) (s) := uniqueDiffOn_Icc (P.a_lt_b)
  have hy1 : ContDiffOn (ℝ) (1) (derivWithin (y) (s)) (s) := hy.derivWithin (hus) (by norm_num)
  have hF : ContDiffOn (ℝ) (1) (fun x => P.L.p (x) * derivWithin (y) (s) (x)) (s) :=
    P.assumptions.p_contDiffOn.mul (hy1)
  refine ⟨fun x hx => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := (hy.differentiableOn (by norm_num) (x) (hx)).hasDerivWithinAt
    rw [show P.L.p (x) * derivWithin (y) (s) (x) / P.L.p (x) = derivWithin (y) (s) (x) by
      field_simp [(P.assumptions.p_pos (x) (hx)).ne']]
    exact h
  · have h := (hF.differentiableOn (by norm_num) (x) (hx)).hasDerivWithinAt
    have := heq (x) (hx)
    simp only [Operator.applyOn] at this
    rw [show -(P.L.q (x) + μ * P.w (x)) * y (x) =
      derivWithin (fun x => P.L.p (x) * derivWithin (y) (s) (x)) (s) (x) by linarith]
    exact h
  · have := hBa
    simp only [BoundaryConditions.Robin.Operator.Satisfies,
      BoundaryConditions.Robin.Operator.apply, Pi.zero_apply, P.assumptions.Ba_c] at this
    change P.Ba.α * P.L.p (P.a) * y (P.a) +
      P.Ba.β * (P.L.p (P.a) * derivWithin (y) (s) (P.a)) = 0
    linear_combination (P.L.p (P.a)) * this
  · have := hBb
    simp only [BoundaryConditions.Robin.Operator.Satisfies,
      BoundaryConditions.Robin.Operator.apply, Pi.zero_apply, P.assumptions.Bb_c] at this
    change P.Bb.α * P.L.p (P.b) * y (P.b) +
      P.Bb.β * (P.L.p (P.b) * derivWithin (y) (s) (P.b)) = 0
    linear_combination (P.L.p (P.b)) * this

/-- A solution pair with both boundary conditions and nonzero initial values `(u(a), v(a))` gives
an eigenvalue, with eigenfunction `u`. -/
theorem mem_eigenvalueSet_of_isSolutionPair {μ : ℝ} {u v : ℝ → ℝ}
    (h : IsSolutionPair (P) (μ) (u) (v)) (ha : SatisfiesBCa (P) (u) (v))
    (hb : SatisfiesBCb (P) (u) (v)) (hne : u (P.a) ≠ 0 ∨ v (P.a) ≠ 0) :
    μ ∈ eigenvalueSet (P) := by
  unfold SatisfiesBCa at ha
  unfold SatisfiesBCb at hb
  set s := Icc (P.a) (P.b) with hs_def
  have hus : UniqueDiffOn (ℝ) (s) := uniqueDiffOn_Icc (P.a_lt_b)
  have ha_mem : P.a ∈ s := left_mem_Icc.2 (P.a_lt_b.le)
  have hb_mem : P.b ∈ s := right_mem_Icc.2 (P.a_lt_b.le)
  have hp_ne : ∀ x ∈ s, P.L.p (x) ≠ 0 := fun x hx => (P.assumptions.p_pos (x) (hx)).ne'
  have hdu : ∀ x ∈ s, derivWithin (u) (s) (x) = v (x) / P.L.p (x) :=
    fun x hx => (h (x) (hx)).1.derivWithin (hus (x) (hx))
  have hdv : ∀ x ∈ s, derivWithin (v) (s) (x) = -(P.L.q (x) + μ * P.w (x)) * u (x) :=
    fun x hx => (h (x) (hx)).2.derivWithin (hus (x) (hx))
  have hflux : EqOn (fun x => P.L.p (x) * derivWithin (u) (s) (x)) (v) (s) := fun x hx => by
    simp only
    rw [hdu (x) (hx)]
    field_simp [hp_ne (x) (hx)]
  have hv1 : ContDiffOn (ℝ) (1) (v) (s) := by
    rw [show (1 : WithTop (ℕ∞)) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin (hus)]
    refine ⟨fun x hx => (h (x) (hx)).2.differentiableWithinAt, fun h0 => absurd (h0) (by simp),
      contDiffOn_zero.2 (?_)⟩
    exact ((continuousOn_q_add_mul_w (P) (μ)).neg.mul (h.continuousOn_fst)).congr
      (fun x hx => hdv (x) (hx))
  have hu2 : ContDiffOn (ℝ) (2) (u) (s) := by
    rw [show (2 : WithTop (ℕ∞)) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin (hus)]
    refine ⟨fun x hx => (h (x) (hx)).1.differentiableWithinAt, fun h0 => absurd (h0) (by simp),
      ?_⟩
    exact ((hv1).div (P.assumptions.p_contDiffOn) (hp_ne)).congr (fun x hx => hdu (x) (hx))
  refine ⟨u, ⟨⟨hu2, fun x hx => ?_⟩, ?_, ?_⟩, ?_⟩
  · simp only [Operator.applyOn]
    rw [derivWithin_congr (hflux) (hflux (hx)), hdv (x) (hx)]
    ring
  · simp only [BoundaryConditions.Robin.Operator.Satisfies,
      BoundaryConditions.Robin.Operator.apply, Pi.zero_apply, P.assumptions.Ba_c]
    rw [hdu (P.a) (ha_mem)]
    have hp := hp_ne (P.a) (ha_mem)
    field_simp
    linear_combination ha
  · simp only [BoundaryConditions.Robin.Operator.Satisfies,
      BoundaryConditions.Robin.Operator.apply, Pi.zero_apply, P.assumptions.Bb_c]
    rw [hdu (P.b) (hb_mem)]
    have hp := hp_ne (P.b) (hb_mem)
    field_simp
    linear_combination hb
  · by_contra hall
    push Not at hall
    have hu0 : u (P.a) = 0 := hall (P.a) (ha_mem)
    have hv0 : v (P.a) ≠ 0 := hne.resolve_left (not_not.2 (hu0))
    have hd0 : derivWithin (u) (s) (P.a) = 0 := by
      rw [derivWithin_congr (f := fun _ => (0 : ℝ)) (fun x hx => hall (x) (hx)) (hu0)]
      simp
    rw [hdu (P.a) (ha_mem)] at hd0
    exact hv0 ((div_eq_zero_iff.1 (hd0)).resolve_right (hp_ne (P.a) (ha_mem)))

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
