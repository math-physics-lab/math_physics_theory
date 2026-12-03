module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Discrete
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Infinite
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Uniqueness

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# The Green's function

Every eigenvalue is nonnegative (`eigenvalue_nonneg`), so `-1` is not an eigenvalue: a solution
pair for `μ = -1` with both boundary conditions vanishes (`IsSolutionPair.eq_zero_of_neg_one`).
Hence the shifted problem `L y - w y = -w h` with the boundary conditions has the Green's function

* `G(x, t) = ua(min x t) ub(max x t) / D` (`GreenPairs.kernel`),

built from solution pairs `(ua, va)`, `(ub, vb)` for `μ = -1` with the boundary condition at `a`,
resp. `b`, whose Wronskian `ub va - ua vb = D` is a nonzero constant (`GreenPairs`,
`nonempty_greenPairs`; the pairs come from the Prüfer angle, `exists_isSolutionPair_sin_cos`, and
the Wronskian is constant by `IsSolutionPair.wronskian_eq`).

The pair form of `L y - w y = -w h` is `y' = v / p`, `v' = -(q - w) y - w h` (`IsForcedPair`). For
`h` continuous on `[a, b]`, `y = ∫ₐᵇ G(·, t) w(t) h(t) dt` (`GreenPairs.op`) solves it with the
boundary conditions (`GreenPairs.isForcedPair_op`), by variation of parameters. Since the solution
is unique, this gives:

* `f = G (f - L f / w)` for `f` twice continuously differentiable with the boundary conditions
  (`GreenPairs.op_eq_of_contDiffOn`);
* `(1 + λ) G X = X` for an eigenfunction `X` for `λ` (`GreenPairs.op_eq_of_isEigenfunction`);
* `G h = 0` only for `h = 0` (`GreenPairs.eq_zero_of_op_eq_zero`);
* if `G h = μ h` with `μ ≠ 0`, then `h` is a multiple of an eigenfunction
  (`GreenPairs.exists_eq_mul_of_op_eq_mul`).

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2
  "Properties of Sturm-Liouville Eigenvalue Problems".
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

variable {P : Problem}

/-! ### Solution pairs -/

/-- A linear combination `(c₁ u₁ + c₂ u₂, c₁ v₁ + c₂ v₂)` of solution pairs is a solution pair. -/
theorem IsSolutionPair.add_mul {μ : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h₁ : IsSolutionPair (P) (μ) (u₁) (v₁)) (h₂ : IsSolutionPair (P) (μ) (u₂) (v₂)) (c₁ c₂ : ℝ) :
    IsSolutionPair (P) (μ) (fun x => c₁ * u₁ (x) + c₂ * u₂ (x))
      (fun x => c₁ * v₁ (x) + c₂ * v₂ (x)) :=
  fun x hx => ⟨((((h₁ (x) (hx)).1.const_mul (c₁)).add
      ((h₂ (x) (hx)).1.const_mul (c₂)))).congr_deriv (by ring),
    ((((h₁ (x) (hx)).2.const_mul (c₁)).add ((h₂ (x) (hx)).2.const_mul (c₂)))).congr_deriv
      (by ring)⟩

/-- The Wronskian `u₁ v₂ - u₂ v₁` of two solution pairs for the same `μ` is constant on
`[a, b]`. -/
theorem IsSolutionPair.wronskian_eq {μ : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (h₁ : IsSolutionPair (P) (μ) (u₁) (v₁)) (h₂ : IsSolutionPair (P) (μ) (u₂) (v₂)) :
    ∀ x ∈ Icc (P.a) (P.b),
      u₁ (x) * v₂ (x) - u₂ (x) * v₁ (x) = u₁ (P.a) * v₂ (P.a) - u₂ (P.a) * v₁ (P.a) := by
  have hd : ∀ x ∈ Icc (P.a) (P.b), HasDerivWithinAt
      (fun x => u₁ (x) * v₂ (x) - u₂ (x) * v₁ (x)) (0) (Icc (P.a) (P.b)) (x) := fun x hx => by
    have hp := (P.assumptions.p_pos (x) (hx)).ne'
    refine (((h₁ (x) (hx)).1.mul ((h₂ (x) (hx)).2)).sub
      ((h₂ (x) (hx)).1.mul ((h₁ (x) (hx)).2))).congr_deriv (?_)
    field_simp
    ring
  exact constant_of_has_deriv_right_zero (fun x hx => (hd (x) (hx)).continuousWithinAt)
    (fun x hx => hasDerivWithinAt_Ici_of_Icc (hd) (x) (hx))

/-- For every `μ` and `θ` there is a solution pair for `μ` with initial values
`(u(a), v(a)) = (sin θ, cos θ)`, from the Prüfer angle with scale `1` and initial value `θ`. -/
theorem exists_isSolutionPair_sin_cos (P : Problem) (μ θ : ℝ) : ∃ u v : ℝ → ℝ,
    IsSolutionPair (P) (μ) (u) (v) ∧ u (P.a) = Real.sin (θ) ∧ v (P.a) = Real.cos (θ) := by
  obtain ⟨φ, hφa, hφ⟩ := exists_prufer_angle (P := P) (one_pos) (μ) (θ)
  obtain ⟨ρ, hρa, -, h⟩ := exists_isSolutionPair_of_prufer (one_pos) (hφ)
  exact ⟨_, _, h, by simp [hρa, hφa], by simp [hρa, hφa]⟩

/-- `-1` is not an eigenvalue (`eigenvalue_nonneg`), so a solution pair for `μ = -1` with both
boundary conditions vanishes on `[a, b]`. -/
theorem IsSolutionPair.eq_zero_of_neg_one {u v : ℝ → ℝ} (h : IsSolutionPair (P) (-1) (u) (v))
    (ha : SatisfiesBCa (P) (u) (v)) (hb : SatisfiesBCb (P) (u) (v)) :
    ∀ x ∈ Icc (P.a) (P.b), u (x) = 0 ∧ v (x) = 0 := by
  by_cases h0 : u (P.a) = 0 ∧ v (P.a) = 0
  · exact h.eq_zero_of_eq_zero (h0.1) (h0.2)
  · have := eigenvalue_nonneg (mem_eigenvalueSet_of_isSolutionPair (h) (ha) (hb) (by tauto))
    norm_num at this

/-- The boundary condition at `a` is linear: it holds for `u₁ - c u₂` if it holds for `u₁` and
`u₂`. -/
theorem SatisfiesBCa.sub_const_mul {u₁ v₁ u₂ v₂ : ℝ → ℝ} (h₁ : SatisfiesBCa (P) (u₁) (v₁))
    (h₂ : SatisfiesBCa (P) (u₂) (v₂)) (c : ℝ) :
    SatisfiesBCa (P) (fun x => u₁ (x) - c * u₂ (x)) (fun x => v₁ (x) - c * v₂ (x)) := by
  unfold SatisfiesBCa at h₁ h₂ ⊢
  linear_combination h₁ - c * h₂

/-- The boundary condition at `b` is linear: it holds for `u₁ - c u₂` if it holds for `u₁` and
`u₂`. -/
theorem SatisfiesBCb.sub_const_mul {u₁ v₁ u₂ v₂ : ℝ → ℝ} (h₁ : SatisfiesBCb (P) (u₁) (v₁))
    (h₂ : SatisfiesBCb (P) (u₂) (v₂)) (c : ℝ) :
    SatisfiesBCb (P) (fun x => u₁ (x) - c * u₂ (x)) (fun x => v₁ (x) - c * v₂ (x)) := by
  unfold SatisfiesBCb at h₁ h₂ ⊢
  linear_combination h₁ - c * h₂

/-- The boundary condition at `a` for `y` gives the one for the pair `(y, p y')`. -/
theorem satisfiesBCa_of_satisfies {y : ℝ → ℝ} (h : P.Ba.Satisfies (Icc (P.a) (P.b)) (0) (y)) :
    SatisfiesBCa (P) (y) (fun x => P.L.p (x) * derivWithin (y) (Icc (P.a) (P.b)) (x)) := by
  simp only [BoundaryConditions.Robin.Operator.Satisfies,
    BoundaryConditions.Robin.Operator.apply, Pi.zero_apply, P.assumptions.Ba_c] at h
  change P.Ba.α * P.L.p (P.a) * y (P.a) +
    P.Ba.β * (P.L.p (P.a) * derivWithin (y) (Icc (P.a) (P.b)) (P.a)) = 0
  linear_combination (P.L.p (P.a)) * h

/-- The boundary condition at `b` for `y` gives the one for the pair `(y, p y')`. -/
theorem satisfiesBCb_of_satisfies {y : ℝ → ℝ} (h : P.Bb.Satisfies (Icc (P.a) (P.b)) (0) (y)) :
    SatisfiesBCb (P) (y) (fun x => P.L.p (x) * derivWithin (y) (Icc (P.a) (P.b)) (x)) := by
  simp only [BoundaryConditions.Robin.Operator.Satisfies,
    BoundaryConditions.Robin.Operator.apply, Pi.zero_apply, P.assumptions.Bb_c] at h
  change P.Bb.α * P.L.p (P.b) * y (P.b) +
    P.Bb.β * (P.L.p (P.b) * derivWithin (y) (Icc (P.a) (P.b)) (P.b)) = 0
  linear_combination (P.L.p (P.b)) * h

/-! ### Forced pairs -/

/-- `(u, v)` solves `u' = v / p`, `v' = -(q - w) u - w h` on `[a, b]`, with derivatives taken
within `[a, b]`: the pair form of `L u - w u = -w h`, with the flux `v = p u'`. -/
def IsForcedPair (P : Problem) (h u v : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (P.a) (P.b), HasDerivWithinAt (u) (v (x) / P.L.p (x)) (Icc (P.a) (P.b)) (x) ∧
    HasDerivWithinAt (v) (-(P.L.q (x) - P.w (x)) * u (x) - P.w (x) * h (x)) (Icc (P.a) (P.b)) (x)

/-- If `(u₁, v₁)` is forced by `h₁ = c h₂` and `(u₂, v₂)` by `h₂`, then `(u₁ - c u₂, v₁ - c v₂)`
is a solution pair for `μ = -1`. -/
theorem IsForcedPair.sub_const_mul {h₁ h₂ u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hf₁ : IsForcedPair (P) (h₁) (u₁) (v₁)) (hf₂ : IsForcedPair (P) (h₂) (u₂) (v₂)) {c : ℝ}
    (hc : ∀ x ∈ Icc (P.a) (P.b), h₁ (x) = c * h₂ (x)) :
    IsSolutionPair (P) (-1) (fun x => u₁ (x) - c * u₂ (x)) (fun x => v₁ (x) - c * v₂ (x)) :=
  fun x hx => ⟨((hf₁ (x) (hx)).1.sub (((hf₂ (x) (hx)).1).const_mul (c))).congr_deriv (by ring),
    ((hf₁ (x) (hx)).2.sub (((hf₂ (x) (hx)).2).const_mul (c))).congr_deriv
      (by rw [hc (x) (hx)]; ring)⟩

/-- A solution pair for `μ` is forced by `h = (1 + μ) u`. -/
theorem IsSolutionPair.isForcedPair {μ : ℝ} {u v : ℝ → ℝ} (h : IsSolutionPair (P) (μ) (u) (v)) :
    IsForcedPair (P) (fun x => (1 + μ) * u (x)) (u) (v) :=
  fun x hx => ⟨(h (x) (hx)).1, (h (x) (hx)).2.congr_deriv (by ring)⟩

/-- A pair forced by `h = c u` is a solution pair for `μ = c - 1`. -/
theorem IsForcedPair.isSolutionPair {h u v : ℝ → ℝ} (hf : IsForcedPair (P) (h) (u) (v)) {c : ℝ}
    (hc : ∀ x ∈ Icc (P.a) (P.b), h (x) = c * u (x)) : IsSolutionPair (P) (c - 1) (u) (v) :=
  fun x hx => ⟨(hf (x) (hx)).1, (hf (x) (hx)).2.congr_deriv (by rw [hc (x) (hx)]; ring)⟩

/-- For `y` twice continuously differentiable on `[a, b]`, `L y` is continuous on `[a, b]`. -/
theorem continuousOn_applyOn {y : ℝ → ℝ} (hy : ContDiffOn (ℝ) (2) (y) (Icc (P.a) (P.b))) :
    ContinuousOn (P.L.applyOn (Icc (P.a) (P.b)) (y)) (Icc (P.a) (P.b)) := by
  have hus : UniqueDiffOn (ℝ) (Icc (P.a) (P.b)) := uniqueDiffOn_Icc (P.a_lt_b)
  have hF : ContDiffOn (ℝ) (1) (fun x => P.L.p (x) * derivWithin (y) (Icc (P.a) (P.b)) (x))
      (Icc (P.a) (P.b)) :=
    P.assumptions.p_contDiffOn.mul (hy.derivWithin (hus) (by norm_num))
  exact (hF.continuousOn_derivWithin (hus) (le_rfl)).add
    (P.assumptions.q_continuousOn.mul (hy.continuousOn))

/-- For `y` twice continuously differentiable on `[a, b]`, `y - L y / w` is continuous on
`[a, b]`. -/
theorem continuousOn_sub_applyOn_div {y : ℝ → ℝ} (hy : ContDiffOn (ℝ) (2) (y) (Icc (P.a) (P.b))) :
    ContinuousOn (fun x => y (x) - P.L.applyOn (Icc (P.a) (P.b)) (y) (x) / P.w (x))
      (Icc (P.a) (P.b)) :=
  hy.continuousOn.sub ((continuousOn_applyOn (hy)).div (P.assumptions.w_continuousOn)
    (fun x hx => (P.assumptions.w_pos (x) (hx)).ne'))

/-- For `y` twice continuously differentiable on `[a, b]`, the pair `(y, p y')` is forced by
`h = y - L y / w`. -/
theorem isForcedPair_of_contDiffOn {y : ℝ → ℝ} (hy : ContDiffOn (ℝ) (2) (y) (Icc (P.a) (P.b))) :
    IsForcedPair (P) (fun x => y (x) - P.L.applyOn (Icc (P.a) (P.b)) (y) (x) / P.w (x)) (y)
      (fun x => P.L.p (x) * derivWithin (y) (Icc (P.a) (P.b)) (x)) := by
  set s := Icc (P.a) (P.b) with hs_def
  have hus : UniqueDiffOn (ℝ) (s) := uniqueDiffOn_Icc (P.a_lt_b)
  have hF : ContDiffOn (ℝ) (1) (fun x => P.L.p (x) * derivWithin (y) (s) (x)) (s) :=
    P.assumptions.p_contDiffOn.mul (hy.derivWithin (hus) (by norm_num))
  intro x hx
  refine ⟨?_, ?_⟩
  · have h := (hy.differentiableOn (by norm_num) (x) (hx)).hasDerivWithinAt
    rw [show P.L.p (x) * derivWithin (y) (s) (x) / P.L.p (x) = derivWithin (y) (s) (x) by
      field_simp [(P.assumptions.p_pos (x) (hx)).ne']]
    exact h
  · have hw := (P.assumptions.w_pos (x) (hx)).ne'
    refine (hF.differentiableOn (by norm_num) (x) (hx)).hasDerivWithinAt.congr_deriv (?_)
    simp only [Operator.applyOn]
    field_simp
    ring

/-! ### The Green's function -/

/-- The data for the Green's function of `L - w`, the shift by `μ = -1`: solution pairs
`(ua, va)` with the boundary condition at `a` and `(ub, vb)` with the boundary condition at `b`,
both for `μ = -1`, with nonzero constant Wronskian `ub va - ua vb = D` on `[a, b]`. -/
structure GreenPairs (P : Problem) where
  /-- The first component of the solution pair with the boundary condition at `a`. -/
  ua : ℝ → ℝ
  /-- The second component (flux) of the solution pair with the boundary condition at `a`. -/
  va : ℝ → ℝ
  /-- The first component of the solution pair with the boundary condition at `b`. -/
  ub : ℝ → ℝ
  /-- The second component (flux) of the solution pair with the boundary condition at `b`. -/
  vb : ℝ → ℝ
  /-- The Wronskian `ub va - ua vb`. -/
  D : ℝ
  /-- `(ua, va)` is a solution pair for `μ = -1`. -/
  isSolutionPair_a : IsSolutionPair (P) (-1) (ua) (va)
  /-- `(ub, vb)` is a solution pair for `μ = -1`. -/
  isSolutionPair_b : IsSolutionPair (P) (-1) (ub) (vb)
  /-- `(ua, va)` satisfies the boundary condition at `a`. -/
  bca : SatisfiesBCa (P) (ua) (va)
  /-- `(ub, vb)` satisfies the boundary condition at `b`. -/
  bcb : SatisfiesBCb (P) (ub) (vb)
  /-- The Wronskian is nonzero. -/
  D_ne : D ≠ 0
  /-- The Wronskian `ub va - ua vb` is the constant `D` on `[a, b]`. -/
  wronskian : ∀ x ∈ Icc (P.a) (P.b), ub (x) * va (x) - ua (x) * vb (x) = D

/-- Green's pairs exist: `(ua, va)` starts at `a` on the boundary condition (Prüfer angle
`pruferInit`), `(ub, vb)` is the combination of the solution pairs with initial values `(1, 0)`
and `(0, 1)` meeting the boundary condition at `b`, and a zero Wronskian would make `ua` an
eigenfunction for `-1`. -/
theorem nonempty_greenPairs (P : Problem) : Nonempty (GreenPairs (P)) := by
  have hab := P.a_lt_b
  have ha_mem : P.a ∈ Icc (P.a) (P.b) := left_mem_Icc.2 (hab.le)
  have hb_mem : P.b ∈ Icc (P.a) (P.b) := right_mem_Icc.2 (hab.le)
  obtain ⟨ua, va, ha, hua, hva⟩ := exists_isSolutionPair_sin_cos (P) (-1) (pruferInit (P) (1))
  have hbca : SatisfiesBCa (P) (ua) (va) := by
    have := pruferInit_spec (P) (1)
    unfold SatisfiesBCa
    rw [hua, hva]
    linear_combination this
  obtain ⟨u₁, v₁, h₁, hu₁, hv₁⟩ := exists_isSolutionPair_sin_cos (P) (-1) (Real.pi / 2)
  obtain ⟨u₂, v₂, h₂, hu₂, hv₂⟩ := exists_isSolutionPair_sin_cos (P) (-1) (0)
  rw [Real.sin_pi_div_two] at hu₁
  rw [Real.cos_pi_div_two] at hv₁
  rw [Real.sin_zero] at hu₂
  rw [Real.cos_zero] at hv₂
  have hW₁₂ := h₁.wronskian_eq (h₂) (P.b) (hb_mem)
  rw [hu₁, hv₁, hu₂, hv₂] at hW₁₂
  set A := P.Bb.α * P.L.p (P.b) with hA_def
  set B := P.Bb.β with hB_def
  set c₁ := A * u₂ (P.b) + B * v₂ (P.b) with hc₁_def
  set c₂ := -(A * u₁ (P.b) + B * v₁ (P.b)) with hc₂_def
  set ub := fun x => c₁ * u₁ (x) + c₂ * u₂ (x) with hub_def
  set vb := fun x => c₁ * v₁ (x) + c₂ * v₂ (x) with hvb_def
  have hb : IsSolutionPair (P) (-1) (ub) (vb) := h₁.add_mul (h₂) (c₁) (c₂)
  have hbcb : SatisfiesBCb (P) (ub) (vb) := by
    unfold SatisfiesBCb
    simp only [hub_def, hvb_def]
    rw [← hA_def, ← hB_def]
    linear_combination (c₁) * hc₂_def - c₂ * hc₁_def
  -- `(ub(b), vb(b)) ≠ 0`, since the boundary coefficients are not both zero.
  have hne_b : ub (P.b) ≠ 0 ∨ vb (P.b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e₁, e₂⟩ := hcon
    simp only [hub_def, hvb_def] at e₁ e₂
    have hc₁0 : c₁ = 0 := by linear_combination (v₂ (P.b)) * e₁ - u₂ (P.b) * e₂ - c₁ * hW₁₂
    have hc₂0 : c₂ = 0 := by linear_combination (-v₁ (P.b)) * e₁ + u₁ (P.b) * e₂ - c₂ * hW₁₂
    have hA0 : A = 0 := by
      linear_combination (-v₁ (P.b)) * hc₁0 - v₂ (P.b) * hc₂0 + (v₁ (P.b)) * hc₁_def +
        v₂ (P.b) * hc₂_def - A * hW₁₂
    have hB0 : B = 0 := by
      linear_combination (u₁ (P.b)) * hc₁0 + u₂ (P.b) * hc₂0 - u₁ (P.b) * hc₁_def -
        u₂ (P.b) * hc₂_def - B * hW₁₂
    rcases bcb_coeff_ne (P) with h | h
    · exact h (hA0)
    · exact h (hB0)
  refine ⟨⟨ua, va, ub, vb, ub (P.a) * va (P.a) - ua (P.a) * vb (P.a), ha, hb, hbca, hbcb, ?_,
    hb.wronskian_eq (ha)⟩⟩
  -- A zero Wronskian makes `ua` satisfy the boundary condition at `b`.
  intro hD
  have hWb := hb.wronskian_eq (ha) (P.b) (hb_mem)
  rw [hD] at hWb
  have hBCb : SatisfiesBCb (P) (ua) (va) := by
    unfold SatisfiesBCb at hbcb ⊢
    rw [← hA_def, ← hB_def] at hbcb ⊢
    rcases hne_b with h | h
    · refine (mul_eq_zero.1 (?_ : (A * ua (P.b) + B * va (P.b)) * ub (P.b) = 0)).resolve_right (h)
      linear_combination (ua (P.b)) * hbcb + B * hWb
    · refine (mul_eq_zero.1 (?_ : (A * ua (P.b) + B * va (P.b)) * vb (P.b) = 0)).resolve_right (h)
      linear_combination (va (P.b)) * hbcb - A * hWb
  obtain ⟨e₁, e₂⟩ := ha.eq_zero_of_neg_one (hbca) (hBCb) (P.a) (ha_mem)
  have := Real.sin_sq_add_cos_sq (pruferInit (P) (1))
  rw [← hua, ← hva, e₁, e₂] at this
  norm_num at this

namespace GreenPairs

variable (g : GreenPairs (P))

/-- The Green's function `G(x, t) = ua(min x t) ub(max x t) / D`. -/
noncomputable def kernel (x t : ℝ) : ℝ :=
  g.ua (min (x) (t)) * g.ub (max (x) (t)) / g.D

/-- The Green's function is symmetric: `G(x, t) = G(t, x)`. -/
theorem kernel_comm (x t : ℝ) : g.kernel (x) (t) = g.kernel (t) (x) := by
  simp only [kernel, min_comm (x) (t), max_comm (x) (t)]

/-- The Green's function is continuous on `[a, b] × [a, b]`. -/
theorem continuousOn_kernel :
    ContinuousOn (fun z : ℝ × ℝ => g.kernel (z.1) (z.2)) (Icc (P.a) (P.b) ×ˢ Icc (P.a) (P.b)) := by
  have hmin : MapsTo (fun z : ℝ × ℝ => min (z.1) (z.2)) (Icc (P.a) (P.b) ×ˢ Icc (P.a) (P.b))
      (Icc (P.a) (P.b)) := fun z hz =>
    ⟨le_min (hz.1.1) (hz.2.1), (min_le_left (_) (_)).trans (hz.1.2)⟩
  have hmax : MapsTo (fun z : ℝ × ℝ => max (z.1) (z.2)) (Icc (P.a) (P.b) ×ˢ Icc (P.a) (P.b))
      (Icc (P.a) (P.b)) := fun z hz =>
    ⟨(hz.1.1).trans (le_max_left (_) (_)), max_le (hz.1.2) (hz.2.2)⟩
  exact ((g.isSolutionPair_a.continuousOn_fst.comp
    ((continuous_fst.min (continuous_snd)).continuousOn) (hmin)).mul
    (g.isSolutionPair_b.continuousOn_fst.comp
      ((continuous_fst.max (continuous_snd)).continuousOn) (hmax))).div_const (_)

/-- The Green's function is continuous in `t ∈ [a, b]` for fixed `x ∈ [a, b]`. -/
theorem continuousOn_kernel_right {x : ℝ} (hx : x ∈ Icc (P.a) (P.b)) :
    ContinuousOn (fun t => g.kernel (x) (t)) (Icc (P.a) (P.b)) :=
  g.continuousOn_kernel.comp (continuousOn_const.prodMk (continuousOn_id))
    (fun _ ht => ⟨hx, ht⟩)

/-- The Green's operator: `(G h)(x) = ∫ₐᵇ G(x, t) w(t) h(t) dt`. -/
noncomputable def op (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (P.a)..(P.b), g.kernel (x) (t) * (P.w (t) * h (t))

/-- Variation of parameters: for `h` continuous on `[a, b]`, `G h` solves `L y - w y = -w h` with
the boundary conditions, in pair form. On `[a, b]`,
`G h = (ub ∫ₐˣ ua w h + ua ∫ₓᵇ ub w h) / D`, with flux `(vb ∫ₐˣ ua w h + va ∫ₓᵇ ub w h) / D`. -/
theorem isForcedPair_op {h : ℝ → ℝ} (hh : ContinuousOn (h) (Icc (P.a) (P.b))) :
    ∃ v, IsForcedPair (P) (h) (g.op (h)) (v) ∧ SatisfiesBCa (P) (g.op (h)) (v) ∧
      SatisfiesBCb (P) (g.op (h)) (v) := by
  have hab := P.a_lt_b
  set s := Icc (P.a) (P.b) with hs_def
  have ha_mem : P.a ∈ s := left_mem_Icc.2 (hab.le)
  have hb_mem : P.b ∈ s := right_mem_Icc.2 (hab.le)
  have hwh : ContinuousOn (fun t => P.w (t) * h (t)) (s) := P.assumptions.w_continuousOn.mul (hh)
  set Fa := fun t => g.ua (t) * (P.w (t) * h (t)) with hFa_def
  set Fb := fun t => g.ub (t) * (P.w (t) * h (t)) with hFb_def
  have hFa : ContinuousOn (Fa) (s) := g.isSolutionPair_a.continuousOn_fst.mul (hwh)
  have hFb : ContinuousOn (Fb) (s) := g.isSolutionPair_b.continuousOn_fst.mul (hwh)
  -- The integrands, extended continuously to `ℝ` by projecting onto `[a, b]`.
  set pr : ℝ → ℝ := fun x => (projIcc (P.a) (P.b) (hab.le) (x) : ℝ) with hpr_def
  have hpr : Continuous (pr) := continuous_subtype_val.comp (continuous_projIcc)
  have hpr_mem : ∀ x, pr (x) ∈ s := fun x => (projIcc (P.a) (P.b) (hab.le) (x)).2
  have hpr_eq : ∀ x ∈ s, pr (x) = x := fun x hx => by
    simp only [hpr_def, projIcc_of_mem (hab.le) (hx)]
  have hFa' : Continuous (fun t => Fa (pr (t))) := hFa.comp_continuous (hpr) (hpr_mem)
  have hFb' : Continuous (fun t => Fb (pr (t))) := hFb.comp_continuous (hpr) (hpr_mem)
  set A := fun x => ∫ t in (P.a)..x, Fa (pr (t)) with hA_def
  set B := fun x => ∫ t in (P.a)..x, Fb (pr (t)) with hB_def
  have hA : ∀ x ∈ s, HasDerivWithinAt (A) (Fa (x)) (s) (x) := fun x hx => by
    have := (hFa'.integral_hasStrictDerivAt (P.a) (x)).hasDerivAt
    rw [hpr_eq (x) (hx)] at this
    exact this.hasDerivWithinAt
  have hB : ∀ x ∈ s, HasDerivWithinAt (B) (Fb (x)) (s) (x) := fun x hx => by
    have := (hFb'.integral_hasStrictDerivAt (P.a) (x)).hasDerivAt
    rw [hpr_eq (x) (hx)] at this
    exact this.hasDerivWithinAt
  set z := fun x => (g.ub (x) * A (x) + g.ua (x) * (B (P.b) - B (x))) / g.D with hz_def
  set ζ := fun x => (g.vb (x) * A (x) + g.va (x) * (B (P.b) - B (x))) / g.D with hζ_def
  -- `G h = z` on `[a, b]`.
  have hopz : ∀ x ∈ s, g.op (h) (x) = z (x) := fun x hx => by
    have hint : IntervalIntegrable (fun t => g.kernel (x) (t) * (P.w (t) * h (t)))
        (MeasureTheory.volume) (P.a) (P.b) :=
      ((g.continuousOn_kernel_right (hx)).mul (hwh)).intervalIntegrable_of_Icc (hab.le)
    have h1 : ∫ t in (P.a)..x, g.kernel (x) (t) * (P.w (t) * h (t)) = g.ub (x) / g.D * A (x) := by
      rw [hA_def, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le (hx.1)] at ht
      have hts : t ∈ s := ⟨ht.1, (ht.2).trans (hx.2)⟩
      simp only [kernel, hFa_def, hpr_eq (t) (hts), min_eq_right (ht.2), max_eq_left (ht.2)]
      ring
    have h2 : ∫ t in x..(P.b), g.kernel (x) (t) * (P.w (t) * h (t)) =
        g.ua (x) / g.D * (B (P.b) - B (x)) := by
      rw [hB_def, intervalIntegral.integral_interval_sub_left ((hFb').intervalIntegrable (_) (_))
        ((hFb').intervalIntegrable (_) (_)), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [uIcc_of_le (hx.2)] at ht
      have hts : t ∈ s := ⟨(hx.1).trans (ht.1), ht.2⟩
      simp only [kernel, hFb_def, hpr_eq (t) (hts), min_eq_left (ht.1), max_eq_right (ht.1)]
      ring
    rw [op, ← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc (hx))))
      (hint.mono_set (uIcc_subset_uIcc_right (Icc_subset_uIcc (hx)))), h1, h2, hz_def]
    ring
  have hz : ∀ x ∈ s, HasDerivWithinAt (z) (ζ (x) / P.L.p (x)) (s) (x) := fun x hx => by
    have hp := (P.assumptions.p_pos (x) (hx)).ne'
    refine ((((g.isSolutionPair_b (x) (hx)).1.mul (hA (x) (hx))).add
      ((g.isSolutionPair_a (x) (hx)).1.mul ((hasDerivWithinAt_const (x) (s) (B (P.b))).sub
        (hB (x) (hx))))).div_const (g.D)).congr_deriv (?_)
    simp only [hζ_def, hFa_def, hFb_def, Pi.sub_apply]
    ring
  have hζ : ∀ x ∈ s, HasDerivWithinAt (ζ)
      (-(P.L.q (x) - P.w (x)) * z (x) - P.w (x) * h (x)) (s) (x) := fun x hx => by
    have hW := g.wronskian (x) (hx)
    have hD : g.D * g.D⁻¹ = 1 := mul_inv_cancel₀ (g.D_ne)
    refine ((((g.isSolutionPair_b (x) (hx)).2.mul (hA (x) (hx))).add
      ((g.isSolutionPair_a (x) (hx)).2.mul ((hasDerivWithinAt_const (x) (s) (B (P.b))).sub
        (hB (x) (hx))))).div_const (g.D)).congr_deriv (?_)
    simp only [hz_def, hFa_def, hFb_def, Pi.sub_apply]
    linear_combination (-(P.w (x) * h (x)) * g.D⁻¹) * hW - (P.w (x) * h (x)) * hD
  have hA0 : A (P.a) = 0 := intervalIntegral.integral_same
  refine ⟨ζ, fun x hx => ⟨(hz (x) (hx)).congr (fun y hy => hopz (y) (hy)) (hopz (x) (hx)), ?_⟩,
    ?_, ?_⟩
  · rw [hopz (x) (hx)]
    exact hζ (x) (hx)
  · unfold SatisfiesBCa
    rw [hopz (P.a) (ha_mem)]
    have := g.bca
    unfold SatisfiesBCa at this
    simp only [hz_def, hζ_def, hA0]
    linear_combination ((B (P.b) - B (P.a)) / g.D) * this
  · unfold SatisfiesBCb
    rw [hopz (P.b) (hb_mem)]
    have := g.bcb
    unfold SatisfiesBCb at this
    simp only [hz_def, hζ_def, sub_self]
    linear_combination (A (P.b) / g.D) * this

/-- For `f` twice continuously differentiable on `[a, b]` with the boundary conditions,
`f = G (f - L f / w)` on `[a, b]`: both sides solve `L y - w y = L f - w f` with the boundary
conditions, and the difference is a solution pair for `-1`. -/
theorem op_eq_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn (ℝ) (2) (f) (Icc (P.a) (P.b)))
    (hBa : P.Ba.Satisfies (Icc (P.a) (P.b)) (0) (f))
    (hBb : P.Bb.Satisfies (Icc (P.a) (P.b)) (0) (f)) :
    ∀ x ∈ Icc (P.a) (P.b),
      g.op (fun x => f (x) - P.L.applyOn (Icc (P.a) (P.b)) (f) (x) / P.w (x)) (x) = f (x) := by
  obtain ⟨v, hv, hva, hvb⟩ := g.isForcedPair_op (continuousOn_sub_applyOn_div (hf))
  have hd := hv.sub_const_mul (isForcedPair_of_contDiffOn (hf)) (c := 1) (fun x _ => by ring)
  intro x hx
  have := (hd.eq_zero_of_neg_one (hva.sub_const_mul (satisfiesBCa_of_satisfies (hBa)) (1))
    (hvb.sub_const_mul (satisfiesBCb_of_satisfies (hBb)) (1)) (x) (hx)).1
  linarith

/-- For an eigenfunction `X` for `μ`, `(1 + μ) G X = X` on `[a, b]`. -/
theorem op_eq_of_isEigenfunction {μ : ℝ} {X : ℝ → ℝ} (hX : IsEigenfunction (P) (μ) (X)) :
    ∀ x ∈ Icc (P.a) (P.b), (1 + μ) * g.op (X) (x) = X (x) := by
  obtain ⟨hpX, hXa, hXb⟩ := isSolutionPair_of_isSolution (hX.1)
  obtain ⟨v, hv, hva, hvb⟩ := g.isForcedPair_op (hpX.continuousOn_fst)
  have hd := hpX.isForcedPair.sub_const_mul (hv) (c := 1 + μ) (fun x _ => rfl)
  intro x hx
  have := (hd.eq_zero_of_neg_one (hXa.sub_const_mul (hva) (_)) (hXb.sub_const_mul (hvb) (_))
    (x) (hx)).1
  linarith

/-- `G h = 0` on `[a, b]` only for `h = 0` on `[a, b]`: the derivatives of `G h` and of its flux
vanish, so `w h = 0`. -/
theorem eq_zero_of_op_eq_zero {h : ℝ → ℝ} (hh : ContinuousOn (h) (Icc (P.a) (P.b)))
    (h0 : ∀ x ∈ Icc (P.a) (P.b), g.op (h) (x) = 0) : ∀ x ∈ Icc (P.a) (P.b), h (x) = 0 := by
  obtain ⟨v, hv, -, -⟩ := g.isForcedPair_op (hh)
  have hus : UniqueDiffOn (ℝ) (Icc (P.a) (P.b)) := uniqueDiffOn_Icc (P.a_lt_b)
  have hv0 : ∀ x ∈ Icc (P.a) (P.b), v (x) = 0 := fun x hx => by
    have h2 : HasDerivWithinAt (g.op (h)) (0) (Icc (P.a) (P.b)) (x) :=
      (hasDerivWithinAt_const (x) (Icc (P.a) (P.b)) (0 : ℝ)).congr (h0) (h0 (x) (hx))
    have := UniqueDiffWithinAt.eq_deriv (_) (hus (x) (hx)) ((hv (x) (hx)).1) (h2)
    exact (div_eq_zero_iff.1 (this)).resolve_right ((P.assumptions.p_pos (x) (hx)).ne')
  intro x hx
  have h2 : HasDerivWithinAt (v) (0) (Icc (P.a) (P.b)) (x) :=
    (hasDerivWithinAt_const (x) (Icc (P.a) (P.b)) (0 : ℝ)).congr (hv0) (hv0 (x) (hx))
  have := UniqueDiffWithinAt.eq_deriv (_) (hus (x) (hx)) ((hv (x) (hx)).2) (h2)
  rw [h0 (x) (hx)] at this
  have hw : P.w (x) * h (x) = 0 := by linarith
  exact (mul_eq_zero.1 (hw)).resolve_left ((P.assumptions.w_pos (x) (hx)).ne')

/-- If `G h = μ h` on `[a, b]` with `μ ≠ 0`, then `h` is a multiple of an eigenfunction `Xₙ`:
`G h` is a solution pair for `μ⁻¹ - 1` with the boundary conditions, so either it vanishes or
`μ⁻¹ - 1` is an eigenvalue `λₙ` and `G h` is proportional to `Xₙ`. -/
theorem exists_eq_mul_of_op_eq_mul {«λₙ» : ℕ → ℝ} (hrange : range («λₙ») = eigenvalueSet (P))
    {Xₙ : ℕ → ℝ → ℝ} (hₙ : ∀ n, IsEigenfunction (P) («λₙ» (n)) (Xₙ (n))) {h : ℝ → ℝ}
    (hh : ContinuousOn (h) (Icc (P.a) (P.b))) {μ : ℝ} (hμ : μ ≠ 0)
    (heq : ∀ x ∈ Icc (P.a) (P.b), g.op (h) (x) = μ * h (x)) :
    ∃ n c, ∀ x ∈ Icc (P.a) (P.b), h (x) = c * Xₙ (n) (x) := by
  obtain ⟨v, hv, hva, hvb⟩ := g.isForcedPair_op (hh)
  have hpair : IsSolutionPair (P) (μ⁻¹ - 1) (g.op (h)) (v) := hv.isSolutionPair (fun x hx => by
    rw [heq (x) (hx), ← mul_assoc, inv_mul_cancel₀ (hμ), one_mul])
  by_cases h0 : g.op (h) (P.a) = 0 ∧ v (P.a) = 0
  · refine ⟨0, 0, fun x hx => ?_⟩
    have := (hpair.eq_zero_of_eq_zero (h0.1) (h0.2) (x) (hx)).1
    rw [heq (x) (hx)] at this
    rw [zero_mul]
    exact (mul_eq_zero.1 (this)).resolve_left (hμ)
  · have hmem := mem_eigenvalueSet_of_isSolutionPair (hpair) (hva) (hvb) (by tauto)
    rw [← hrange] at hmem
    obtain ⟨n, hn⟩ := hmem
    obtain ⟨hpX, hXa, -⟩ := isSolutionPair_of_isSolution ((hₙ (n)).1)
    rw [hn] at hpX
    have hXne : Xₙ (n) (P.a) ≠ 0 ∨
        P.L.p (P.a) * derivWithin (Xₙ (n)) (Icc (P.a) (P.b)) (P.a) ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨x, hx, hXx⟩ := (hₙ (n)).2
      exact hXx ((hpX.eq_zero_of_eq_zero (hc.1) (hc.2) (x) (hx)).1)
    obtain ⟨c, hc⟩ := hpair.eq_mul_of_satisfiesBCa (hpX) (hva) (hXa) (hXne)
    refine ⟨n, μ⁻¹ * c, fun x hx => ?_⟩
    have := (hc (x) (hx)).1
    rw [heq (x) (hx)] at this
    rw [mul_assoc, ← this, ← mul_assoc, inv_mul_cancel₀ (hμ), one_mul]

end GreenPairs

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
