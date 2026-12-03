module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.GreenOperator

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Proof of `steklov_expansion`

Steklov's theorem: a twice continuously differentiable function satisfying the boundary
conditions is the sum of its Fourier series in the eigenfunctions, which converges absolutely and
uniformly on `[a, b]` (`steklov_expansion_proof`). The eigenvalues `λ₀ < λ₁ < ⋯` are given as a
strictly increasing sequence whose range is the eigenvalue set.

The proof goes through the Green's function `G` of `L - w` (the shift by `-1`, which is not an
eigenvalue) and the Hilbert space `L²(w)`:

* `f = G h` with `h = f - L f / w` continuous (`GreenPairs.op_eq_of_contDiffOn`), and
  `(1 + λₙ) G Xₙ = Xₙ` (`GreenPairs.op_eq_of_isEigenfunction`). By the symmetry of `G`
  (`GreenPairs.isSymmetric_opT`), `⟪h, Xₙ⟫ = (1 + λₙ) ⟪f, Xₙ⟫` and
  `Xₙ(x) = (1 + λₙ) ⟪G(x, ·), Xₙ⟫`. So with the normalized eigenfunctions `êₙ` (orthonormal by
  `IsSolutionPair.integral_mul_eq_zero`) the terms of the series are
  `cₙ Xₙ(x) = ⟪h, êₙ⟫ ⟪êₙ, G(x, ·)⟫`;
* Bessel's inequality (`Orthonormal.inner_products_summable`) for `h` and for `G(x, ·)`, whose
  norm is bounded in `x` (`GreenPairs.exists_norm_kernelL2_le`), and
  `|a b| ≤ (t a² + b² / t) / 2` (`abs_mul_le_half_add`) give absolute convergence and a uniform
  bound `(t ∑_{n ≥ N} ⟪h, êₙ⟫² + M² / t) / 2` on the tails;
* completeness identifies the sum: extend `(êₙ)` to a Hilbert basis
  (`Orthonormal.exists_hilbertBasis_extension`). The other basis vectors are orthogonal to all
  eigenfunctions, so the Green's operator vanishes on them
  (`GreenPairs.opT_eq_zero_of_mem_orthogonal`, from the spectral theorem for compact symmetric
  operators), and the Parseval identity `⟪h, G(x, ·)⟫ = ∑ₙ ⟪h, êₙ⟫ ⟪êₙ, G(x, ·)⟫`
  (`HilbertBasis.hasSum_inner_mul_inner`) shows that the series sums to `(G h)(x) = f(x)`.

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2
  "Properties of Sturm-Liouville Eigenvalue Problems".
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

/-- Weighted AM–GM: `|a b| ≤ (t a² + b² / t) / 2` for `t > 0`. -/
theorem abs_mul_le_half_add {a b t : ℝ} (ht : 0 < t) : |a * b| ≤ (t * a ^ 2 + b ^ 2 / t) / 2 := by
  have key : |a| * |b| * (2 * t) ≤ t * a ^ 2 * t + b ^ 2 := by
    rw [← sq_abs (a), ← sq_abs (b)]
    nlinarith [sq_nonneg (t * |a| - |b|)]
  rw [abs_mul, le_div_iff₀ (two_pos), add_div' (_) (_) (_) (ht.ne'), le_div_iff₀ (ht)]
  linarith

/-- Proof of `steklov_expansion`: let `λ₀ < λ₁ < ⋯` be the eigenvalues of `P` in increasing order
and `Xₙ` an eigenfunction for `λₙ`. If `f` is twice continuously differentiable on `[a, b]` and
satisfies the boundary conditions, then its Fourier series `∑ₙ cₙ Xₙ` converges to `f` absolutely
and uniformly on `[a, b]`. -/
theorem steklov_expansion_proof (P : Problem) {«λₙ» : ℕ → ℝ} (hmono : StrictMono («λₙ»))
    (hrange : Set.range («λₙ») = eigenvalueSet (P)) {Xₙ : ℕ → ℝ → ℝ}
    (hₙ : ∀ n, IsEigenfunction (P) («λₙ» (n)) (Xₙ (n))) {f : ℝ → ℝ}
    (hf : ContDiffOn (ℝ) (2) (f) (Set.Icc (P.a) (P.b)))
    (hBa : P.Ba.Satisfies (Set.Icc (P.a) (P.b)) (0) (f))
    (hBb : P.Bb.Satisfies (Set.Icc (P.a) (P.b)) (0) (f)) :
    (∀ x ∈ Set.Icc (P.a) (P.b),
      Summable (fun n => |fourierCoeff (P) (Xₙ (n)) (f) * Xₙ (n) (x)|)) ∧
    TendstoUniformlyOn
      (fun N x => ∑ n ∈ Finset.range (N), fourierCoeff (P) (Xₙ (n)) (f) * Xₙ (n) (x))
      (f) (Filter.atTop) (Set.Icc (P.a) (P.b)) := by
  obtain ⟨g⟩ := nonempty_greenPairs (P)
  set s := Icc (P.a) (P.b) with hs_def
  -- The eigenfunctions in `L²(w)`, and their normalizations `êₙ`.
  set e : ℕ → L2w (P) := fun n => toL2 ((hₙ (n)).continuousOn) with he_def
  have he_orth : ∀ n m, n ≠ m → ⟪e (n), e (m)⟫_ℝ = 0 := fun n m hnm => by
    obtain ⟨hpn, hna, hnb⟩ := isSolutionPair_of_isSolution ((hₙ (n)).1)
    obtain ⟨hpm, hma, hmb⟩ := isSolutionPair_of_isSolution ((hₙ (m)).1)
    rw [he_def, inner_toL2, ← hpn.integral_mul_eq_zero (hpm) (hna) (hma) (hnb) (hmb)
      (hmono.injective.ne (hnm))]
    congr 1
    ext x
    ring
  have he_ne : ∀ n, e (n) ≠ 0 := fun n h0 => by
    obtain ⟨x, hx, hXx⟩ := (hₙ (n)).2
    exact hXx (eq_zero_of_toL2_eq_zero (_) (h0) (x) (hx))
  set ê : ℕ → L2w (P) := fun n => ‖e (n)‖⁻¹ • e (n) with hê_def
  have hê : Orthonormal (ℝ) (ê) := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with hij
    · subst hij
      have hn := norm_ne_zero_iff.2 (he_ne (i))
      rw [hê_def, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    · rw [hê_def, real_inner_smul_left, real_inner_smul_right, he_orth (i) (j) (hij), mul_zero,
        mul_zero]
  -- `f = G h` with `h = f - L f / w`, so `f = T h` in `L²(w)`.
  set h := fun x => f (x) - P.L.applyOn (s) (f) (x) / P.w (x) with hh_def
  have hhc : ContinuousOn (h) (s) := continuousOn_sub_applyOn_div (hf)
  have hfc : ContinuousOn (f) (s) := hf.continuousOn
  have hfh := g.op_eq_of_contDiffOn (hf) (hBa) (hBb)
  have hTh : g.opT (toL2 (hhc)) = toL2 (hfc) := by
    change bcfToL2 (P) (g.opK (toL2 (hhc))) = bcfToL2 (P) (toBCF (hfc))
    congr 1
    ext x
    rw [g.opK_toL2_apply, toBCF_apply, hfh (x) (x.2)]
  have hl : ∀ n, 1 + «λₙ» (n) ≠ 0 := fun n => by
    have := eigenvalue_nonneg (P := P) (⟨Xₙ (n), hₙ (n)⟩ : IsEigenvalue (P) («λₙ» (n)))
    positivity
  -- `⟪G(x, ·), Xₙ⟫ = Xₙ(x) / (1 + λₙ)` and `⟪h, Xₙ⟫ = (1 + λₙ) ⟪f, Xₙ⟫`.
  have hke : ∀ n (x : s), ⟪g.kernelL2 (x), e (n)⟫_ℝ = (1 + «λₙ» (n))⁻¹ * Xₙ (n) (x) :=
    fun n x => by
      rw [← GreenPairs.opK_apply, he_def, g.opK_toL2_apply, ← g.op_eq_of_isEigenfunction (hₙ (n))
        (x) (x.2), ← mul_assoc, inv_mul_cancel₀ (hl (n)), one_mul]
  have hhe : ∀ n, ⟪toL2 (hhc), e (n)⟫_ℝ = (1 + «λₙ» (n)) * ⟪toL2 (hfc), e (n)⟫_ℝ := fun n => by
    have hsym : ⟪g.opT (toL2 (hhc)), e (n)⟫_ℝ = ⟪toL2 (hhc), g.opT (e (n))⟫_ℝ :=
      g.isSymmetric_opT (_) (_)
    rw [hTh, he_def, g.opT_toL2_of_isEigenfunction (hₙ (n)), real_inner_smul_right] at hsym
    rw [hsym, ← mul_assoc, mul_inv_cancel₀ (hl (n)), one_mul]
  -- The terms of the series: `cₙ Xₙ(x) = ⟪h, êₙ⟫ ⟪êₙ, G(x, ·)⟫`.
  have hterm : ∀ n (x : s), fourierCoeff (P) (Xₙ (n)) (f) * Xₙ (n) (x) =
      ⟪toL2 (hhc), ê (n)⟫_ℝ * ⟪ê (n), g.kernelL2 (x)⟫_ℝ := fun n x => by
    have hn := norm_ne_zero_iff.2 (he_ne (n))
    have hnorm : ∫ x in (P.a)..(P.b), Xₙ (n) (x) ^ 2 * P.w (x) = ‖e (n)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, he_def, inner_toL2]
      congr 1
      ext x
      ring
    rw [fourierCoeff, hnorm, hê_def, real_inner_smul_right, real_inner_smul_left, hhe,
      real_inner_comm (g.kernelL2 (x)) (e (n)), hke, he_def, inner_toL2]
    field_simp [hl (n)]
  -- Bessel's inequality for `h` and for `G(x, ·)`, with `‖G(x, ·)‖ ≤ M`.
  set α : ℕ → ℝ := fun n => ⟪toL2 (hhc), ê (n)⟫_ℝ with hα_def
  set β : s → ℕ → ℝ := fun x n => ⟪ê (n), g.kernelL2 (x)⟫_ℝ with hβ_def
  have hα : Summable (fun n => α (n) ^ 2) :=
    (hê.inner_products_summable (toL2 (hhc))).congr (fun n => by
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm])
  obtain ⟨M, hM0, hM⟩ := g.exists_norm_kernelL2_le
  have hβ : ∀ x, Summable (fun n => β (x) (n) ^ 2) ∧ ∑' n, β (x) (n) ^ 2 ≤ M ^ 2 := fun x =>
    ⟨(hê.inner_products_summable (g.kernelL2 (x))).congr (fun n => by
      rw [Real.norm_eq_abs, sq_abs]), by
      have := hê.tsum_inner_products_le (g.kernelL2 (x))
      simp only [Real.norm_eq_abs, sq_abs] at this
      exact this.trans (pow_le_pow_left₀ (norm_nonneg (_)) (hM (x)) (2))⟩
  -- Completeness: the series `∑ₙ ⟪h, êₙ⟫ ⟪êₙ, G(x, ·)⟫` sums to `⟪h, G(x, ·)⟫ = f(x)`. Extend
  -- `(êₙ)` to a Hilbert basis `b`; the other basis vectors are orthogonal to the eigenfunctions, so
  -- `T` and hence `K` vanish on them.
  have hsum : ∀ x : s, HasSum (fun n => α (n) * β (x) (n)) (f (x)) := by
    intro x
    have hinj : Function.Injective (ê) := hê.linearIndependent.injective
    obtain ⟨W, b, hsW, hb⟩ :=
      ((orthonormal_subtype_range (hinj)).2 (hê)).exists_hilbertBasis_extension
    set emb : ℕ → W := fun n => ⟨ê (n), hsW (mem_range_self (n))⟩ with hemb_def
    have hemb : Function.Injective (emb) := fun n m hnm => hinj (congrArg (Subtype.val) (hnm))
    have hbe : ∀ n, b (emb (n)) = ê (n) := fun n => by
      rw [hb]
    have hzero : ∀ i ∉ range (emb), ⟪toL2 (hhc), b (i)⟫_ℝ * ⟪b (i), g.kernelL2 (x)⟫_ℝ = 0 := by
      intro i hi
      have hiê : ∀ n, ⟪e (n), b (i)⟫_ℝ = 0 := fun n => by
        have hne : emb (n) ≠ i := fun h => hi ⟨n, h⟩
        have h0 : ⟪ê (n), b (i)⟫_ℝ = 0 := by
          rw [← hbe (n)]
          exact b.orthonormal.2 (hne)
        have hen : e (n) = ‖e (n)‖ • ê (n) := by
          rw [hê_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (he_ne (n))), one_smul]
        rw [hen, real_inner_smul_left, h0, mul_zero]
      have hiV : b (i) ∈ (Submodule.span (ℝ) (range (e)))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        induction hu using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨n, rfl⟩ := hy
          exact hiê (n)
        | zero => exact inner_zero_left (_)
        | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
        | smul c y _ hy => rw [real_inner_smul_left, hy, mul_zero]
      have hK : g.opK (b (i)) = 0 :=
        eq_zero_of_bcfToL2_eq_zero (g.opT_eq_zero_of_mem_orthogonal (hrange) (hₙ) (hiV))
      have : ⟪b (i), g.kernelL2 (x)⟫_ℝ = 0 := by
        rw [real_inner_comm, ← GreenPairs.opK_apply, hK]
        rfl
      rw [this, mul_zero]
    have h1 := (hemb.hasSum_iff (hzero)).2 (b.hasSum_inner_mul_inner (toL2 (hhc)) (g.kernelL2 (x)))
    have hval : ⟪toL2 (hhc), g.kernelL2 (x)⟫_ℝ = f (x) := by
      rw [real_inner_comm, ← GreenPairs.opK_apply, g.opK_toL2_apply, hfh (x) (x.2)]
    rw [hval] at h1
    convert h1 using 1
    ext n
    simp only [Function.comp_apply, hbe, hα_def, hβ_def]
  refine ⟨fun x hx => ?_, ?_⟩
  · -- Absolute convergence: `|αₙ βₙ| ≤ (αₙ² + βₙ²) / 2`.
    refine ((hα.add ((hβ (⟨x, hx⟩)).1)).div_const (2)).of_nonneg_of_le (fun n => abs_nonneg (_))
      (fun n => ?_)
    rw [hterm (n) (⟨x, hx⟩)]
    simpa using abs_mul_le_half_add (a := α (n)) (b := β (⟨x, hx⟩) (n)) (one_pos)
  · -- Uniform convergence: the tail is `≤ (t ∑_{n ≥ N} αₙ² + M² / t) / 2` for every `t > 0`.
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set t := (M ^ 2 + 1) / ε with ht_def
    have ht : 0 < t := by positivity
    have hMt : M ^ 2 / t < ε := by
      rw [ht_def, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    filter_upwards [(tendsto_sum_nat_add (fun n => α (n) ^ 2)).eventually
      (gt_mem_nhds (div_pos (hε) (ht)))] with N hN x hx
    set y : s := ⟨x, hx⟩ with hy_def
    have hS : ∑ n ∈ Finset.range (N), fourierCoeff (P) (Xₙ (n)) (f) * Xₙ (n) (x) =
        ∑ n ∈ Finset.range (N), α (n) * β (y) (n) :=
      Finset.sum_congr (rfl) (fun n _ => hterm (n) (y))
    have hs := (hasSum_nat_add_iff' (N)).2 (hsum (y))
    have hA := ((summable_nat_add_iff (N)).2 (hα)).hasSum
    have hB := ((summable_nat_add_iff (N)).2 ((hβ (y)).1)).hasSum
    have hBle : ∑' n, β (y) (n + N) ^ 2 ≤ M ^ 2 := by
      have := ((hβ (y)).1).sum_add_tsum_nat_add (N)
      have h0 : 0 ≤ ∑ n ∈ Finset.range (N), β (y) (n) ^ 2 :=
        Finset.sum_nonneg (fun n _ => sq_nonneg (_))
      linarith [(hβ (y)).2]
    have hG := ((hA.mul_left (t)).add (hB.div_const (t))).div_const (2)
    have hle : ∀ n, |α (n + N) * β (y) (n + N)| ≤
        (t * α (n + N) ^ 2 + β (y) (n + N) ^ 2 / t) / 2 := fun n => abs_mul_le_half_add (ht)
    have hup := hasSum_le (fun n => (le_abs_self (_)).trans (hle (n))) (hs) (hG)
    have hlo := hasSum_le (f := fun n => -(α (n + N) * β (y) (n + N)))
      (fun n => (neg_le_abs (_)).trans (hle (n))) (hs.neg) (hG)
    rw [Real.dist_eq, hS]
    have hfx : f (x) = f (y) := rfl
    rw [hfx]
    refine (abs_le.2 ⟨by linarith, hup⟩).trans_lt (?_)
    have h1 : t * ∑' n, α (n + N) ^ 2 < ε := by
      rw [lt_div_iff₀ (ht), mul_comm] at hN
      exact hN
    have h2 : (∑' n, β (y) (n + N) ^ 2) / t ≤ M ^ 2 / t := div_le_div_of_nonneg_right (hBle) (ht.le)
    linarith

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
