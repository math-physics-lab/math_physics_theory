module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Green

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# The Green's operator on `L²(w)`

The Green's operator `G h = ∫ₐᵇ G(·, t) w(t) h(t) dt` extends to a compact symmetric operator on
the Hilbert space `L²(w)` of square integrable functions on `[a, b]` for the weight `w`, and the
spectral theorem for such operators shows that the eigenfunctions are complete:

* `L²(w)` is `Lp ℝ 2` for the measure `w(x) dx` on the subtype `[a, b]` (`weightMeasure`), and a
  function continuous on `[a, b]` gives an element of `L²(w)` (`toL2`), with
  `⟪f, g⟫ = ∫ₐᵇ f g w` (`inner_toL2`); a continuous function is zero in `L²(w)` only if it
  vanishes on `[a, b]` (`eq_zero_of_toL2_eq_zero`);
* `x ↦ G(x, ·)` is continuous into `L²(w)` (`GreenPairs.kernelL2`), and `(K f)(x) = ⟪G(x, ·), f⟫`
  defines a bounded operator `K` from `L²(w)` to the bounded continuous functions on `[a, b]`
  (`GreenPairs.opK`) with `K h = G h` for continuous `h` (`GreenPairs.opK_toL2_apply`); `K` is
  compact by the Arzelà–Ascoli theorem (`GreenPairs.isCompactOperator_opK`);
* the Green's operator `T` on `L²(w)` (`GreenPairs.opT`) is compact and symmetric
  (`GreenPairs.isCompactOperator_opT`, `GreenPairs.isSymmetric_opT`, by Fubini and the symmetry
  of `G`), and its eigenvectors for nonzero eigenvalues are multiples of eigenfunctions
  (`GreenPairs.exists_eq_smul_of_opT_eq_smul`);
* completeness: `T` vanishes on the orthogonal complement `V` of the eigenfunctions
  (`GreenPairs.opT_eq_zero_of_mem_orthogonal`). Indeed `V` is invariant under `T`, and by the
  spectral theorem the restriction of `T` to `V` is zero, since its eigenvectors for nonzero
  eigenvalues would be eigenfunctions orthogonal to all eigenfunctions.
-/

@[expose] public section

open MeasureTheory Set
open scoped BoundedContinuousFunction InnerProductSpace

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

variable {P : Problem}

/-! ### The space `L²(w)` -/

/-- The weighted measure `w(x) dx` on the subtype `[a, b]`. -/
noncomputable def weightMeasure (P : Problem) : Measure (Icc (P.a) (P.b)) :=
  (Measure.comap (Subtype.val) (volume : Measure (ℝ))).withDensity
    (fun x => ENNReal.ofReal (P.w (x)))

/-- The weight `w` is continuous on the subtype `[a, b]`. -/
theorem continuous_w_subtype (P : Problem) : Continuous (fun x : Icc (P.a) (P.b) => P.w (x)) :=
  continuousOn_iff_continuous_domRestrict.1 (P.assumptions.w_continuousOn)

/-- The weighted measure is finite, since `w` is integrable on `[a, b]`. -/
instance (P : Problem) : IsFiniteMeasure (weightMeasure (P)) :=
  isFiniteMeasure_withDensity_ofReal
    (((integrableOn_iff_comap_subtypeVal (measurableSet_Icc)).1
      (P.assumptions.w_continuousOn.integrableOn_Icc)).hasFiniteIntegral)

/-- Integrals for the weighted measure are weighted integrals over `[a, b]`:
`∫ F dw = ∫ₐᵇ w F`. -/
theorem integral_weightMeasure (P : Problem) (F : ℝ → ℝ) :
    ∫ x, F (x) ∂(weightMeasure (P)) = ∫ x in (P.a)..(P.b), P.w (x) * F (x) := by
  have hmeas : Measurable (fun x : Icc (P.a) (P.b) => (P.w (x)).toNNReal) :=
    (continuous_real_toNNReal.comp (continuous_w_subtype (P))).measurable
  rw [weightMeasure, show (fun x : Icc (P.a) (P.b) => ENNReal.ofReal (P.w (x))) =
    fun x : Icc (P.a) (P.b) => ((P.w (x)).toNNReal : ENNReal) from rfl,
    integral_withDensity_eq_integral_smul (hmeas),
    integral_subtype_comap (measurableSet_Icc) (fun x => (P.w (x)).toNNReal • F (x)),
    intervalIntegral.integral_of_le (P.a_lt_b.le), ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun (measurableSet_Icc) (fun x hx => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal (_) ((P.assumptions.w_pos (x) (hx)).le)]

/-- The space `L²(w)` of square integrable functions on `[a, b]` for the weight `w`. -/
abbrev L2w (P : Problem) : Type := Lp (ℝ) (2) (weightMeasure (P))

/-- A function continuous on `[a, b]` as a bounded continuous function on the subtype
`[a, b]`. -/
noncomputable def toBCF {f : ℝ → ℝ} (hf : ContinuousOn (f) (Icc (P.a) (P.b))) :
    Icc (P.a) (P.b) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => f (x), continuousOn_iff_continuous_domRestrict.1 (hf)⟩

/-- `toBCF f` is `f` on `[a, b]`. -/
@[simp]
theorem toBCF_apply {f : ℝ → ℝ} (hf : ContinuousOn (f) (Icc (P.a) (P.b))) (x : Icc (P.a) (P.b)) :
    toBCF (hf) (x) = f (x) :=
  rfl

/-- The embedding of the bounded continuous functions on `[a, b]` into `L²(w)`. -/
noncomputable def bcfToL2 (P : Problem) : (Icc (P.a) (P.b) →ᵇ ℝ) →L[ℝ] L2w (P) :=
  BoundedContinuousFunction.toLp (E := ℝ) (2) (weightMeasure (P)) (ℝ)

/-- A function continuous on `[a, b]` as an element of `L²(w)`. -/
noncomputable def toL2 {f : ℝ → ℝ} (hf : ContinuousOn (f) (Icc (P.a) (P.b))) : L2w (P) :=
  bcfToL2 (P) (toBCF (hf))

/-- The inner product of bounded continuous functions in `L²(w)`: `⟪u, v⟫ = ∫ v u dw`. -/
theorem inner_bcfToL2 (u v : Icc (P.a) (P.b) →ᵇ ℝ) :
    ⟪bcfToL2 (P) (u), bcfToL2 (P) (v)⟫_ℝ = ∫ x, v (x) * u (x) ∂(weightMeasure (P)) := by
  simp [bcfToL2, BoundedContinuousFunction.inner_toLp]

/-- The inner product in `L²(w)` of functions continuous on `[a, b]`:
`⟪f, g⟫ = ∫ₐᵇ f g w`. -/
theorem inner_toL2 {f g : ℝ → ℝ} (hf : ContinuousOn (f) (Icc (P.a) (P.b)))
    (hg : ContinuousOn (g) (Icc (P.a) (P.b))) :
    ⟪toL2 (hf), toL2 (hg)⟫_ℝ = ∫ x in (P.a)..(P.b), f (x) * g (x) * P.w (x) := by
  rw [toL2, toL2, inner_bcfToL2]
  simp only [toBCF_apply]
  rw [integral_weightMeasure (P) (fun x => g (x) * f (x))]
  congr 1
  ext x
  ring

/-- A function continuous on `[a, b]` is zero in `L²(w)` only if it vanishes on `[a, b]`. -/
theorem eq_zero_of_toL2_eq_zero {f : ℝ → ℝ} (hf : ContinuousOn (f) (Icc (P.a) (P.b)))
    (h0 : toL2 (hf) = 0) : ∀ x ∈ Icc (P.a) (P.b), f (x) = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨c, hc, hfc⟩ := hc
  have hpos : 0 < ∫ x in (P.a)..(P.b), f (x) * f (x) * P.w (x) :=
    intervalIntegral.integral_pos (P.a_lt_b) (((hf).mul (hf)).mul (P.assumptions.w_continuousOn))
      (fun x hx => mul_nonneg (mul_self_nonneg (_))
        ((P.assumptions.w_pos (x) (Ioc_subset_Icc_self (hx))).le))
      ⟨c, hc, mul_pos (mul_self_pos.2 (hfc)) (P.assumptions.w_pos (c) (hc))⟩
  rw [← inner_toL2 (hf) (hf), h0, inner_zero_left] at hpos
  exact lt_irrefl (_) (hpos)

/-- A bounded continuous function on the subtype `[a, b]`, extended to `ℝ` by projecting onto
`[a, b]`. -/
noncomputable def extendBCF (P : Problem) (u : Icc (P.a) (P.b) →ᵇ ℝ) (x : ℝ) : ℝ :=
  u (projIcc (P.a) (P.b) (P.a_lt_b.le) (x))

/-- The extension of a bounded continuous function is continuous. -/
theorem continuous_extendBCF (u : Icc (P.a) (P.b) →ᵇ ℝ) : Continuous (extendBCF (P) (u)) :=
  u.continuous.comp (continuous_projIcc)

/-- The extension agrees with the function on `[a, b]`. -/
theorem toBCF_extendBCF (u : Icc (P.a) (P.b) →ᵇ ℝ) :
    toBCF ((continuous_extendBCF (u)).continuousOn) = u := by
  ext x
  simp [extendBCF, projIcc_val]

/-- A bounded continuous function is zero in `L²(w)` only if it is zero. -/
theorem eq_zero_of_bcfToL2_eq_zero {u : Icc (P.a) (P.b) →ᵇ ℝ} (h0 : bcfToL2 (P) (u) = 0) :
    u = 0 := by
  have h := eq_zero_of_toL2_eq_zero ((continuous_extendBCF (u)).continuousOn)
    (by rw [toL2, toBCF_extendBCF]; exact h0)
  ext x
  have := h (x) (x.2)
  simpa [extendBCF, projIcc_val] using this

/-- An eigenfunction is continuous on `[a, b]`. -/
theorem IsEigenfunction.continuousOn {μ : ℝ} {X : ℝ → ℝ} (hX : IsEigenfunction (P) (μ) (X)) :
    ContinuousOn (X) (Icc (P.a) (P.b)) :=
  hX.1.1.1.continuousOn

/-! ### The Green's operator -/

namespace GreenPairs

variable (g : GreenPairs (P))

/-- The Green's function is continuous on the square `[a, b] × [a, b]` of subtypes. -/
theorem continuous_kernel_subtype :
    Continuous (fun z : Icc (P.a) (P.b) × Icc (P.a) (P.b) => g.kernel (z.1) (z.2)) :=
  g.continuousOn_kernel.comp_continuous ((continuous_subtype_val.comp (continuous_fst)).prodMk
    (continuous_subtype_val.comp (continuous_snd))) (fun z => ⟨z.1.2, z.2.2⟩)

/-- `G(x, ·)` as a bounded continuous function on `[a, b]`, for `x ∈ [a, b]`. -/
noncomputable def kernelBCF (x : Icc (P.a) (P.b)) : Icc (P.a) (P.b) →ᵇ ℝ :=
  toBCF (g.continuousOn_kernel_right (x.2))

/-- `x ↦ G(x, ·)` is continuous into the bounded continuous functions, by uniform continuity of
`G` on the compact square. -/
theorem continuous_kernelBCF : Continuous (g.kernelBCF) := by
  have hu := CompactSpace.uniformContinuous_of_continuous (g.continuous_kernel_subtype)
  rw [Metric.uniformContinuous_iff] at hu
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ, hδε⟩ := hu (ε / 2) (half_pos (hε))
  refine ⟨δ, hδ, fun y hy => lt_of_le_of_lt
    ((BoundedContinuousFunction.dist_le ((half_pos (hε)).le)).2 (fun t => ?_))
      (half_lt_self (hε))⟩
  refine (hδε (a := (y, t)) (b := (x, t)) (?_)).le
  rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
  exact hy

/-- `G(x, ·)` as an element of `L²(w)`, for `x ∈ [a, b]`. -/
noncomputable def kernelL2 (x : Icc (P.a) (P.b)) : L2w (P) :=
  bcfToL2 (P) (g.kernelBCF (x))

/-- `x ↦ G(x, ·)` is continuous into `L²(w)`. -/
theorem continuous_kernelL2 : Continuous (g.kernelL2) :=
  (bcfToL2 (P)).continuous.comp (g.continuous_kernelBCF)

/-- `‖G(x, ·)‖` is bounded in `L²(w)`. -/
theorem exists_norm_kernelL2_le : ∃ M, 0 ≤ M ∧ ∀ x, ‖g.kernelL2 (x)‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (g.continuous_kernelL2.continuousOn)
  exact ⟨max (C) (0), le_max_right (_) (_),
    fun x => (hC (x) (mem_univ (_))).trans (le_max_left (_) (_))⟩

/-- `(K f)(x) = ⟪G(x, ·), f⟫` as a bounded continuous function on `[a, b]`. -/
noncomputable def opKFun (f : L2w (P)) : Icc (P.a) (P.b) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => ⟪g.kernelL2 (x), f⟫_ℝ, g.continuous_kernelL2.inner (continuous_const)⟩

/-- The operator `(K f)(x) = ⟪G(x, ·), f⟫ = ∫ G(x, t) f(t) w(t) dt` from `L²(w)` to the bounded
continuous functions on `[a, b]`. -/
noncomputable def opK : L2w (P) →L[ℝ] (Icc (P.a) (P.b) →ᵇ ℝ) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := g.opKFun
      map_add' := fun f₁ f₂ => by
        ext x
        simp [opKFun, inner_add_right]
      map_smul' := fun c f => by
        ext x
        simp [opKFun, inner_smul_right] }
    (by
      obtain ⟨M, hM0, hM⟩ := g.exists_norm_kernelL2_le
      refine ⟨M, fun f => (BoundedContinuousFunction.norm_le (by positivity)).2 (fun x => ?_)⟩
      exact (norm_inner_le_norm (_) (_)).trans
        (mul_le_mul_of_nonneg_right (hM (x)) (norm_nonneg (_))))

/-- `(K f)(x) = ⟪G(x, ·), f⟫`. -/
@[simp]
theorem opK_apply (f : L2w (P)) (x : Icc (P.a) (P.b)) : g.opK (f) (x) = ⟪g.kernelL2 (x), f⟫_ℝ :=
  rfl

/-- On continuous functions, `K` is the Green's operator: `K h = G h` on `[a, b]`. -/
theorem opK_toL2_apply {h : ℝ → ℝ} (hh : ContinuousOn (h) (Icc (P.a) (P.b)))
    (x : Icc (P.a) (P.b)) : g.opK (toL2 (hh)) (x) = g.op (h) (x) := by
  rw [opK_apply, kernelL2, kernelBCF, ← toL2, inner_toL2, op]
  congr 1
  ext t
  ring

/-- `K` is compact, by the Arzelà–Ascoli theorem: the image of the unit ball is bounded by
`sup ‖G(x, ·)‖` and equicontinuous, since `|(K f)(x) - (K f)(y)| ≤ ‖G(x, ·) - G(y, ·)‖ ‖f‖`. -/
theorem isCompactOperator_opK : IsCompactOperator (g.opK) := by
  obtain ⟨M, hM0, hM⟩ := g.exists_norm_kernelL2_le
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  refine ⟨Metric.ball (0) (1), Metric.ball_mem_nhds (_) (one_pos), ?_⟩
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) (M))
    (isCompact_closedBall (_) (_)) (_) (?_) (?_)
  · rintro _ x ⟨f, hf, rfl⟩
    rw [mem_closedBall_zero_iff, opK_apply]
    calc ‖⟪g.kernelL2 (x), f⟫_ℝ‖ ≤ ‖g.kernelL2 (x)‖ * ‖f‖ := norm_inner_le_norm (_) (_)
      _ ≤ M * 1 := mul_le_mul (hM (x)) ((mem_ball_zero_iff.1 (hf)).le) (norm_nonneg (_)) (hM0)
      _ = M := mul_one (_)
  · intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hc := g.continuous_kernelL2
    rw [Metric.continuous_iff] at hc
    obtain ⟨δ, hδ, hδε⟩ := hc (x₀) (ε) (hε)
    refine ⟨δ, hδ, fun x hx i => ?_⟩
    obtain ⟨_, ⟨f, hf, rfl⟩⟩ := i
    simp only [opK_apply, Real.dist_eq, ← inner_sub_left]
    calc |⟪g.kernelL2 (x₀) - g.kernelL2 (x), f⟫_ℝ| ≤ ‖g.kernelL2 (x₀) - g.kernelL2 (x)‖ * ‖f‖ :=
          abs_real_inner_le_norm (_) (_)
      _ ≤ ‖g.kernelL2 (x₀) - g.kernelL2 (x)‖ * 1 :=
          mul_le_mul_of_nonneg_left ((mem_ball_zero_iff.1 (hf)).le) (norm_nonneg (_))
      _ < ε := by rw [mul_one, ← dist_eq_norm, dist_comm]; exact hδε (x) (hx)

/-- The Green's operator `T = G` on `L²(w)`. -/
noncomputable def opT : L2w (P) →L[ℝ] L2w (P) :=
  (bcfToL2 (P)).comp (g.opK)

/-- `T f = K f`, as an element of `L²(w)`. -/
theorem opT_apply (f : L2w (P)) : g.opT (f) = bcfToL2 (P) (g.opK (f)) :=
  rfl

/-- `T` is compact. -/
theorem isCompactOperator_opT : IsCompactOperator (g.opT) :=
  g.isCompactOperator_opK.clm_comp (bcfToL2 (P))

/-- `T` is symmetric: by density it suffices to take bounded continuous `u`, `v`, and then
`⟪T u, v⟫ = ∫∫ G(x, t) u(t) v(x) = ⟪u, T v⟫` by Fubini and `G(x, t) = G(t, x)`. -/
theorem isSymmetric_opT : (g.opT : L2w (P) →ₗ[ℝ] L2w (P)).IsSymmetric := by
  intro f₁ f₂
  refine (BoundedContinuousFunction.toLp_denseRange (E := ℝ) (μ := weightMeasure (P)) (𝕜 := ℝ)
    (p := 2) (by norm_num)).induction_on₂
    (p := fun f₁ f₂ => ⟪g.opT (f₁), f₂⟫_ℝ = ⟪f₁, g.opT (f₂)⟫_ℝ) (?_) (fun u v => ?_) (f₁) (f₂)
  · exact isClosed_eq ((g.opT.continuous.comp (continuous_fst)).inner (continuous_snd))
      ((continuous_fst).inner (g.opT.continuous.comp (continuous_snd)))
  · change ⟪g.opT (bcfToL2 (P) (u)), bcfToL2 (P) (v)⟫_ℝ =
      ⟪bcfToL2 (P) (u), g.opT (bcfToL2 (P) (v))⟫_ℝ
    simp only [opT_apply, inner_bcfToL2, opK_apply, kernelL2]
    simp only [kernelBCF, toBCF_apply]
    simp_rw [← integral_const_mul, ← integral_mul_const]
    have hint : Integrable (Function.uncurry (fun (x : Icc (P.a) (P.b)) (y : Icc (P.a) (P.b)) =>
        v (y) * g.kernel (x) (y) * u (x))) ((weightMeasure (P)).prod (weightMeasure (P))) :=
      (BoundedContinuousFunction.mkOfCompact ⟨fun z : Icc (P.a) (P.b) × Icc (P.a) (P.b) =>
        v (z.2) * g.kernel (z.1) (z.2) * u (z.1), ((v.continuous.comp (continuous_snd)).mul
          (g.continuous_kernel_subtype)).mul (u.continuous.comp (continuous_fst))⟩).integrable (_)
    rw [integral_integral_swap (hint)]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
    simp only [g.kernel_comm (t) (x)]
    ring

/-- For an eigenfunction `X` for `μ`, `T X = (1 + μ)⁻¹ X` in `L²(w)`. -/
theorem opT_toL2_of_isEigenfunction {μ : ℝ} {X : ℝ → ℝ} (hX : IsEigenfunction (P) (μ) (X)) :
    g.opT (toL2 (hX.continuousOn)) = (1 + μ)⁻¹ • toL2 (hX.continuousOn) := by
  have hμ : 1 + μ ≠ 0 := by
    have := eigenvalue_nonneg (P := P) (⟨X, hX⟩ : IsEigenvalue (P) (μ))
    positivity
  have hK : g.opK (toL2 (hX.continuousOn)) = (1 + μ)⁻¹ • toBCF (hX.continuousOn) := by
    ext x
    rw [g.opK_toL2_apply, BoundedContinuousFunction.smul_apply, toBCF_apply, smul_eq_mul,
      ← g.op_eq_of_isEigenfunction (hX) (x) (x.2), ← mul_assoc, inv_mul_cancel₀ (hμ), one_mul]
  rw [opT_apply, hK, map_smul, toL2]

/-- An eigenvector of `T` for an eigenvalue `μ ≠ 0` is a multiple of an eigenfunction: it is
`μ⁻¹ K v`, continuous, and solves `G h = μ h` (`exists_eq_mul_of_op_eq_mul`). -/
theorem exists_eq_smul_of_opT_eq_smul {«λₙ» : ℕ → ℝ} (hrange : range («λₙ») = eigenvalueSet (P))
    {Xₙ : ℕ → ℝ → ℝ} (hₙ : ∀ n, IsEigenfunction (P) («λₙ» (n)) (Xₙ (n))) {v : L2w (P)} {μ : ℝ}
    (hμ : μ ≠ 0) (hv : g.opT (v) = μ • v) : ∃ n, ∃ c : ℝ, v = c • toL2 ((hₙ (n)).continuousOn) := by
  set y := μ⁻¹ • g.opK (v) with hy_def
  have hvy : v = bcfToL2 (P) (y) := by
    rw [hy_def, map_smul, ← opT_apply, hv, smul_smul, inv_mul_cancel₀ (hμ), one_smul]
  have hKy : g.opK (bcfToL2 (P) (y)) = μ • y := by
    rw [← hvy, hy_def, smul_smul, mul_inv_cancel₀ (hμ), one_smul]
  have hyc := (continuous_extendBCF (y)).continuousOn (s := Icc (P.a) (P.b))
  have hext : ∀ x : Icc (P.a) (P.b), extendBCF (P) (y) (x) = y (x) := fun x => by
    simp [extendBCF, projIcc_val]
  have heq : ∀ x ∈ Icc (P.a) (P.b), g.op (extendBCF (P) (y)) (x) =
      μ * extendBCF (P) (y) (x) := fun x hx => by
    rw [← g.opK_toL2_apply (hyc) (⟨x, hx⟩), toL2, toBCF_extendBCF, hKy, hext (⟨x, hx⟩)]
    rfl
  obtain ⟨n, c, hc⟩ := g.exists_eq_mul_of_op_eq_mul (hrange) (hₙ) (hyc) (hμ) (heq)
  refine ⟨n, c, ?_⟩
  rw [hvy, toL2, ← map_smul]
  congr 1
  ext x
  rw [← hext (x), hc (x) (x.2)]
  rfl

/-- Completeness of the eigenfunctions: `T` vanishes on the orthogonal complement `V` of the
eigenfunctions. `V` is invariant under `T`, and the restriction of `T` to `V` is compact and
symmetric with no nonzero eigenvalue (an eigenvector would be an eigenfunction orthogonal to
itself), hence zero by the spectral theorem. -/
theorem opT_eq_zero_of_mem_orthogonal {«λₙ» : ℕ → ℝ} (hrange : range («λₙ») = eigenvalueSet (P))
    {Xₙ : ℕ → ℝ → ℝ} (hₙ : ∀ n, IsEigenfunction (P) («λₙ» (n)) (Xₙ (n))) {v : L2w (P)}
    (hv : v ∈ (Submodule.span (ℝ) (range (fun n => toL2 ((hₙ (n)).continuousOn))))ᗮ) :
    g.opT (v) = 0 := by
  set E := Submodule.span (ℝ) (range (fun n => toL2 ((hₙ (n)).continuousOn))) with hE_def
  have hspan : ∀ u ∈ E, g.opT (u) ∈ E := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      rw [g.opT_toL2_of_isEigenfunction (hₙ (n))]
      exact Submodule.smul_mem (_) (_) (Submodule.subset_span ⟨n, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem (hx) (hy)
    | smul a x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem (_) (_) (hx)
  have hinv : ∀ v ∈ Eᗮ, g.opT (v) ∈ Eᗮ := fun v hv => by
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    have : ⟪g.opT (u), v⟫_ℝ = ⟪u, g.opT (v)⟫_ℝ := g.isSymmetric_opT (u) (v)
    rw [← this]
    exact hv (_) (hspan (u) (hu))
  let S := g.opT.restrict (hinv)
  have hS_compact : IsCompactOperator (S) := g.isCompactOperator_opT.restrict' (hinv)
  have hS_symm : (S : Eᗮ →ₗ[ℝ] Eᗮ).IsSymmetric := g.isSymmetric_opT.restrict_invariant (hinv)
  have hS0 : S = 0 := by
    rw [← ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero (hS_compact) (hS_symm)]
    intro μ hμ
    by_contra hμ0
    obtain ⟨⟨w, hwV⟩, hw₁, hw₂⟩ := hμ.exists_hasEigenvector
    rw [Module.End.mem_genEigenspace_one] at hw₁
    have hSw : g.opT (w) = μ • w := congrArg (Subtype.val) (hw₁)
    obtain ⟨n, c, hc⟩ := g.exists_eq_smul_of_opT_eq_smul (hrange) (hₙ) (hμ0) (hSw)
    have hn : ⟪toL2 ((hₙ (n)).continuousOn), w⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal (_) (_)).1 (hwV) (_) (Submodule.subset_span ⟨n, rfl⟩)
    have hww : ⟪w, w⟫_ℝ = 0 := by
      nth_rewrite 1 [hc]
      rw [inner_smul_left, hn, mul_zero]
    exact hw₂ (Subtype.ext (inner_self_eq_zero.1 (hww)))
  have := congrArg (fun S : Eᗮ →L[ℝ] Eᗮ => ((S ⟨v, hv⟩ : Eᗮ) : L2w (P))) (hS0)
  simpa [S] using this

end GreenPairs

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
