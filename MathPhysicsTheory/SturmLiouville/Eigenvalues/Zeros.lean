module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Comparison
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Uniqueness

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Proof of `isEigenfunction_zeros_encard`

Oscillation theorem: an eigenfunction for the `n`-th eigenvalue `λₙ` has exactly `n` zeros in
`(a, b)` (`isEigenfunction_zeros_encard_proof`). The eigenvalues `λ₀ < λ₁ < ⋯` are given as a
strictly increasing sequence whose range is the eigenvalue set.

The proof uses the Prüfer angle `φ_ℓ` with scale `1` and the initial value `θ₀ ∈ [0, π / 2]` that
meets the boundary condition at `a` (`pruferInit_one_mem`). Put `Λ(ℓ) = φ_ℓ(b)`:

* an eigenfunction for `μ` is `c ρ sin φ_μ` with `c ≠ 0`, `ρ > 0`, and `Λ(μ)` meets the boundary
  condition at `b` (`IsEigenfunction.eq_mul_prufer`, by uniqueness of solution pairs);
* the angles meeting the boundary condition at `b` differ by multiples of `π`
  (`exists_int_of_add_eq_zero`), so `Λ(λᵢ) = r + mᵢ π` with a fixed `r ∈ (0, π]`;
* `Λ` is continuous, strictly increasing and positive, and `Λ(ℓ) < r` for some `ℓ`
  (`continuous_prufer_right`, `lt_of_prufer_lt`, `int_mul_pi_lt_of_prufer`, `exists_prufer_lt`).
  So `i ↦ mᵢ` is strictly increasing with `m₀ ≥ 0`, and every `j ∈ ℕ` is some `mᵢ`: by the
  intermediate value theorem `Λ(μ) = r + j π` for some `μ`, which is an eigenvalue
  (`mem_eigenvalueSet_of_prufer`). Hence `mₙ = n` (`eq_of_strictMono_of_forall_exists`);
* `Λ(λₙ) = r + n π ∈ (n π, (n + 1) π]`, so `sin φ_{λₙ}`, and the eigenfunction, has exactly `n`
  zeros in `(a, b)` (`encard_zeros_of_prufer`).

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2
  "Properties of Sturm-Liouville Eigenvalue Problems".
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

variable {P : Problem}

/-- Two angles `s`, `t` on the line `A sin + B cos = 0`, `(A, B) ≠ 0`, differ by a multiple of
`π`. -/
theorem exists_int_of_add_eq_zero {A B s t : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (hs : A * Real.sin (s) + B * Real.cos (s) = 0) (ht : A * Real.sin (t) + B * Real.cos (t) = 0) :
    ∃ k : ℤ, s = t + k * Real.pi := by
  have hW := wronskian_eq_zero_of_add_eq_zero (hAB) (hs) (ht)
  have h0 : Real.sin (s - t) = 0 := by
    rw [Real.sin_sub]
    linarith
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (h0)
  exact ⟨k, by linarith⟩

/-- The line `A sin + B cos = 0` is invariant under shifts by multiples of `π`. -/
theorem add_int_mul_pi_eq_zero {A B t : ℝ} (ht : A * Real.sin (t) + B * Real.cos (t) = 0)
    (k : ℤ) : A * Real.sin (t + k * Real.pi) + B * Real.cos (t + k * Real.pi) = 0 := by
  rw [Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
  linear_combination ((-1 : ℝ) ^ k) * ht

/-- A strictly increasing `m : ℕ → ℤ` with `m 0 ≥ 0` satisfies `n ≤ m n`. -/
theorem natCast_le_of_strictMono {m : ℕ → ℤ} (hm : StrictMono (m)) (h0 : 0 ≤ m (0)) (n : ℕ) :
    (n : ℤ) ≤ m (n) := by
  induction n with
  | zero => simpa using h0
  | succ k ih =>
    have : m (k) < m (k + 1) := hm (Nat.lt_succ_self (k))
    push_cast
    omega

/-- A strictly increasing `m : ℕ → ℤ` with `m 0 ≥ 0` that takes every value `j ∈ ℕ` is the
identity. -/
theorem eq_of_strictMono_of_forall_exists {m : ℕ → ℤ} (hm : StrictMono (m)) (h0 : 0 ≤ m (0))
    (hs : ∀ j : ℕ, ∃ i, m (i) = j) (n : ℕ) : m (n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨i, hi⟩ := hs (n)
    rcases lt_trichotomy (i) (n) with h | rfl | h
    · have := ih (i) (h)
      omega
    · exact hi
    · have := hm (h)
      have := natCast_le_of_strictMono (hm) (h0) (n)
      omega

/-- An eigenfunction for `μ` in terms of the Prüfer angle `φ` for `μ` with scale `1` and initial
value `pruferInit`: `X = c ρ sin φ` on `[a, b]` with `c ≠ 0` and `ρ > 0`, and `φ(b)` meets the
boundary condition at `b`, `α₂ p(b) sin φ(b) + β₂ cos φ(b) = 0`. -/
theorem IsEigenfunction.eq_mul_prufer {μ : ℝ} {X : ℝ → ℝ} (hX : IsEigenfunction (P) (μ) (X))
    {φ : ℝ → ℝ} (hφ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (1) (μ) (x) (φ (x))) (Icc (P.a) (P.b)) (x))
    (hφa : φ (P.a) = pruferInit (P) (1)) :
    ∃ ρ : ℝ → ℝ, (∀ x, 0 < ρ (x)) ∧ ∃ c ≠ 0,
      (∀ x ∈ Icc (P.a) (P.b), X (x) = c * (ρ (x) * Real.sin (φ (x)))) ∧
      P.Bb.α * P.L.p (P.b) * Real.sin (φ (P.b)) + P.Bb.β * Real.cos (φ (P.b)) = 0 := by
  obtain ⟨hsol, x₀, hx₀, hX₀⟩ := hX
  obtain ⟨h₁, ha₁, hb₁⟩ := isSolutionPair_of_isSolution (hsol)
  obtain ⟨ρ, hρa, hρ, h₂⟩ := exists_isSolutionPair_of_prufer (one_pos) (hφ)
  have ha₂ : SatisfiesBCa (P) (fun x => ρ (x) * Real.sin (φ (x)))
      (fun x => 1 * (ρ (x) * Real.cos (φ (x)))) := by
    change P.Ba.α * P.L.p (P.a) * (ρ (P.a) * Real.sin (φ (P.a))) +
      P.Ba.β * (1 * (ρ (P.a) * Real.cos (φ (P.a)))) = 0
    rw [hρa, hφa]
    linear_combination pruferInit_spec (P) (1)
  have hne : ρ (P.a) * Real.sin (φ (P.a)) ≠ 0 ∨ 1 * (ρ (P.a) * Real.cos (φ (P.a))) ≠ 0 := by
    rw [hρa, one_mul, one_mul, one_mul]
    by_contra hc
    push Not at hc
    have := Real.sin_sq_add_cos_sq (φ (P.a))
    rw [hc.1, hc.2] at this
    norm_num at this
  obtain ⟨c, hc⟩ := h₁.eq_mul_of_satisfiesBCa (h₂) (ha₁) (ha₂) (hne)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hX₀ (by simpa using (hc (x₀) (hx₀)).1)
  have hb_mem : P.b ∈ Icc (P.a) (P.b) := right_mem_Icc.2 (P.a_lt_b.le)
  refine ⟨ρ, hρ, c, hc0, fun x hx => (hc (x) (hx)).1, ?_⟩
  have hb : SatisfiesBCb (P) (X) (fun x => P.L.p (x) * derivWithin (X) (Icc (P.a) (P.b)) (x)) :=
    hb₁
  unfold SatisfiesBCb at hb
  have e₁ := (hc (P.b) (hb_mem)).1
  have e₂ := (hc (P.b) (hb_mem)).2
  have key : c * ρ (P.b) * (P.Bb.α * P.L.p (P.b) * Real.sin (φ (P.b)) +
      P.Bb.β * Real.cos (φ (P.b))) = 0 := by
    linear_combination hb - P.Bb.α * P.L.p (P.b) * e₁ - P.Bb.β * e₂
  exact (mul_eq_zero.1 (key)).resolve_left (mul_ne_zero (hc0) ((hρ (P.b)).ne'))

/-- Proof of `isEigenfunction_zeros_encard`: if `λ₀ < λ₁ < ⋯` are the eigenvalues of `P` in
increasing order, then an eigenfunction `Xₙ` for `λₙ` has exactly `n` zeros in `(a, b)`. -/
theorem isEigenfunction_zeros_encard_proof (P : Problem) {«λₙ» : ℕ → ℝ}
    (hmono : StrictMono («λₙ»)) (hrange : Set.range («λₙ») = eigenvalueSet (P)) {n : ℕ}
    {Xₙ : ℝ → ℝ} (hₙ : IsEigenfunction (P) («λₙ» (n)) (Xₙ)) :
    {x | x ∈ Set.Ioo (P.a) (P.b) ∧ Xₙ (x) = 0}.encard = n := by
  have hab := P.a_lt_b
  have hπ := Real.pi_pos
  set s := Icc (P.a) (P.b) with hs_def
  -- The Prüfer angles `Φ ℓ` from `θ₀`, and `Λ ℓ = Φ ℓ b`.
  set θ₀ := pruferInit (P) (1) with hθ₀_def
  obtain ⟨hθ₀0, hθ₀π⟩ := pruferInit_one_mem (P)
  have hex : ∀ ℓ, ∃ φ : ℝ → ℝ, φ (P.a) = θ₀ ∧ ∀ x ∈ s,
      HasDerivWithinAt (φ) (prufer (P) (1) (ℓ) (x) (φ (x))) (s) (x) :=
    fun ℓ => exists_prufer_angle (one_pos) (ℓ) (θ₀)
  choose Φ hΦa hΦ using hex
  set Λ := fun ℓ => Φ (ℓ) (P.b) with hΛ_def
  have hΛc : Continuous (Λ) := continuous_prufer_right (hΦa) (hΦ)
  have hΛm : StrictMono (Λ) := fun ℓ₁ ℓ₂ h =>
    lt_of_prufer_lt (h) (hΦ (ℓ₁)) (hΦ (ℓ₂)) (by rw [hΦa, hΦa])
  have hΛpos : ∀ ℓ, 0 < Λ (ℓ) := fun ℓ => by
    have := int_mul_pi_lt_of_prufer (hΦ (ℓ)) (left_mem_Icc.2 (hab.le)) (0)
      (by rw [hΦa, Int.cast_zero, zero_mul]; exact hθ₀0) (P.b) ⟨hab, le_rfl⟩
    simpa using this
  -- The angles `Λ (λᵢ)` meet the boundary condition at `b`.
  have hbcb : ∀ i, P.Bb.α * P.L.p (P.b) * Real.sin (Λ («λₙ» (i))) +
      P.Bb.β * Real.cos (Λ («λₙ» (i))) = 0 := fun i => by
    obtain ⟨X, hX⟩ : «λₙ» (i) ∈ eigenvalueSet (P) := hrange ▸ mem_range_self (i)
    obtain ⟨-, -, -, -, -, h⟩ := hX.eq_mul_prufer (hΦ («λₙ» (i))) (hΦa («λₙ» (i)))
    exact h
  -- `Λ (λ₀) = r + m₀ π` with `r ∈ (0, π]`.
  set t₀ := Λ («λₙ» (0)) with ht₀_def
  set m₀ : ℤ := ⌈t₀ / Real.pi⌉ - 1 with hm₀_def
  set r := t₀ - m₀ * Real.pi with hr_def
  have hr : 0 < r ∧ r ≤ Real.pi := by
    have h1 := (div_le_iff₀ (hπ)).1 (Int.le_ceil (t₀ / Real.pi))
    have h2 : ((⌈t₀ / Real.pi⌉ : ℤ) - 1 : ℝ) * Real.pi < t₀ :=
      (lt_div_iff₀ (hπ)).1 (by linarith [Int.ceil_lt_add_one (t₀ / Real.pi)])
    simp only [hr_def, hm₀_def]
    push_cast
    constructor <;> nlinarith
  -- `Λ (λᵢ) = r + mᵢ π`.
  have hidx : ∀ i, ∃ m : ℤ, Λ («λₙ» (i)) = r + m * Real.pi := fun i => by
    obtain ⟨k, hk⟩ := exists_int_of_add_eq_zero (bcb_coeff_ne (P)) (hbcb (i)) (hbcb (0))
    exact ⟨k + m₀, by rw [hk, hr_def]; push_cast; ring⟩
  choose m hm using hidx
  have hmm : StrictMono (m) := fun i j hij => by
    have := hΛm (hmono (hij))
    rw [hm, hm] at this
    have : (m (i) : ℝ) < m (j) := lt_of_mul_lt_mul_right (by linarith) (hπ.le)
    exact_mod_cast this
  have hm0 : 0 ≤ m (0) := by
    have := hΛpos («λₙ» (0))
    rw [hm (0)] at this
    have : (-1 : ℝ) < m (0) := by nlinarith
    have : (-1 : ℤ) < m (0) := by exact_mod_cast this
    omega
  -- Every `j ∈ ℕ` is some `mᵢ`.
  have hsurj : ∀ j : ℕ, ∃ i, m (i) = j := by
    intro j
    obtain ⟨ℓ₀, hℓ₀⟩ := exists_prufer_lt (P) (hr.1)
    have hlow : Λ (ℓ₀) < r := hℓ₀ (Φ (ℓ₀)) (by rw [hΦa]; exact hθ₀π) (hΦ (ℓ₀))
    have hmj : (j : ℝ) ≤ m (j) := by exact_mod_cast natCast_le_of_strictMono (hmm) (hm0) (j)
    have hT : r + j * Real.pi ≤ Λ («λₙ» (j)) := by
      rw [hm (j)]
      nlinarith
    have hj0 : (0 : ℝ) ≤ j * Real.pi := by positivity
    have hlt : ℓ₀ < «λₙ» (j) := hΛm.lt_iff_lt.1 (by linarith)
    obtain ⟨μ, -, e⟩ := intermediate_value_Icc (hlt.le) (hΛc.continuousOn)
      (show r + j * Real.pi ∈ Icc (Λ (ℓ₀)) (Λ («λₙ» (j))) from ⟨by linarith, hT⟩)
    have hbμ : P.Bb.α * P.L.p (P.b) * Real.sin (Φ (μ) (P.b)) +
        P.Bb.β * (1 * Real.cos (Φ (μ) (P.b))) = 0 := by
      have h := add_int_mul_pi_eq_zero (hbcb (0)) ((j : ℤ) - m (0))
      have e' : Φ (μ) (P.b) = Λ («λₙ» (0)) + (((j : ℤ) - m (0) : ℤ) : ℝ) * Real.pi := by
        change Λ (μ) = _
        rw [e, hm (0)]
        push_cast
        ring
      rw [one_mul, e']
      exact h
    have hμ : μ ∈ eigenvalueSet (P) := mem_eigenvalueSet_of_prufer (one_pos) (hΦ (μ))
      (by rw [hΦa]; exact pruferInit_spec (P) (1)) (hbμ)
    rw [← hrange] at hμ
    obtain ⟨i, hi⟩ := hμ
    refine ⟨i, ?_⟩
    have := hm (i)
    rw [hi, e] at this
    have : (m (i) : ℝ) = j := (mul_right_cancel₀ (hπ.ne') (by linarith)).symm
    exact_mod_cast this
  have hmn := eq_of_strictMono_of_forall_exists (hmm) (hm0) (hsurj) (n)
  -- The zeros of `Xₙ` are the zeros of `sin φ_{λₙ}`.
  obtain ⟨ρ, hρ, c, hc0, hX, -⟩ := hₙ.eq_mul_prufer (hΦ («λₙ» (n))) (hΦa («λₙ» (n)))
  have hZ : {x | x ∈ Ioo (P.a) (P.b) ∧ Xₙ (x) = 0} =
      {x | x ∈ Ioo (P.a) (P.b) ∧ Real.sin (Φ («λₙ» (n)) (x)) = 0} := by
    ext x
    refine and_congr_right (fun hx => ?_)
    rw [hX (x) (Ioo_subset_Icc_self (hx)), mul_eq_zero, mul_eq_zero]
    simp [hc0, (hρ (x)).ne']
  have hΛn : Φ («λₙ» (n)) (P.b) = r + n * Real.pi := by
    change Λ («λₙ» (n)) = _
    rw [hm (n), hmn]
    push_cast
    ring
  rw [hZ]
  exact encard_zeros_of_prufer (hΦ («λₙ» (n))) (by rw [hΦa]; exact hθ₀0)
    (by rw [hΦa]; linarith) (by rw [hΛn]; linarith [hr.1]) (by rw [hΛn]; linarith [hr.2])

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
