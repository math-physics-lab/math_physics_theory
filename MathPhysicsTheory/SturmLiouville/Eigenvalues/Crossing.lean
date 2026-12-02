module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Infinite

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Zeros and the Prüfer angle

The Prüfer angle with scale `σ = 1` solves `φ' = cos² φ / p + (q + ℓ w) sin² φ` (`prufer_one`).
At a multiple of `π` the right side is `1 / p > 0` (`prufer_int_mul_pi`), so the angle crosses the
multiples of `π` only upwards: once `φ(x₀) ≥ k π`, `φ > k π` on `(x₀, b]`
(`int_mul_pi_lt_of_prufer`). The zeros of `sin φ` in `(a, b)` are therefore the points where `φ`
crosses `π, 2 π, …`, one point for each: if `0 ≤ φ(a) < π` and `N π < φ(b) ≤ (N + 1) π`, then
`sin φ` has exactly `N` zeros in `(a, b)` (`encard_zeros_of_prufer`).

The comparison arguments use barriers: if `φ(x₀) ≤ c` and the right side is negative at `φ = c`,
then `φ ≤ c` on `[x₀, b]` (`le_of_prufer_neg`), and symmetrically (`le_of_prufer_pos`).

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2
  "Properties of Sturm-Liouville Eigenvalue Problems".
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

variable {P : Problem}

/-- The Prüfer right side with scale `1`: `cos² φ / p + (q + ℓ w) sin² φ`. -/
theorem prufer_one (P : Problem) (ℓ x φ : ℝ) : prufer (P) (1) (ℓ) (x) (φ) =
    Real.cos (φ) ^ 2 / P.L.p (x) + (P.L.q (x) + ℓ * P.w (x)) * Real.sin (φ) ^ 2 := by
  simp [prufer]

/-- At a multiple of `π` the Prüfer right side is `σ / p`. -/
theorem prufer_int_mul_pi (P : Problem) (σ ℓ x : ℝ) (k : ℤ) :
    prufer (P) (σ) (ℓ) (x) (k * Real.pi) = σ / P.L.p (x) := by
  have hs := Real.sin_int_mul_pi (k)
  have hc : Real.cos (k * Real.pi) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (k * Real.pi)
    rw [hs] at this
    linarith
  simp [prufer, hs, hc]

/-- The initial angle with scale `1` lies in `[0, π / 2]`, by `α₁ β₁ ≤ 0`. -/
theorem pruferInit_one_mem (P : Problem) :
    0 ≤ pruferInit (P) (1) ∧ pruferInit (P) (1) ≤ Real.pi / 2 := by
  by_cases h : P.Ba.α * P.L.p (P.a) = 0
  · simp only [pruferInit, h, ↓reduceIte]
    exact ⟨by positivity, le_rfl⟩
  · simp only [pruferInit, h, ↓reduceIte]
    refine ⟨Real.arctan_nonneg.2 (?_), (Real.arctan_lt_pi_div_two (_)).le⟩
    have hp := P.assumptions.p_pos (P.a) (left_mem_Icc.2 (P.a_lt_b.le))
    have e : -(P.Ba.β * 1) / (P.Ba.α * P.L.p (P.a)) =
        -(P.Ba.α * P.Ba.β) * P.L.p (P.a) / (P.Ba.α * P.L.p (P.a)) ^ 2 := by
      field_simp
    rw [e]
    exact div_nonneg (mul_nonneg (neg_nonneg.2 (P.assumptions.Ba_mul_nonpos)) (hp.le))
      (sq_nonneg (_))

/-- A positive derivative at `y` within `[a, b]` makes `f` smaller just to the left of `y`. -/
theorem exists_lt_of_hasDerivWithinAt_pos {f : ℝ → ℝ} {d a b x₀ y : ℝ}
    (hf : HasDerivWithinAt (f) (d) (Icc (a) (b)) (y)) (hd : 0 < d) (hx₀ : a ≤ x₀) (hy : x₀ < y)
    (hyb : y ≤ b) : ∃ t ∈ Ioo (x₀) (y), f (t) < f (y) := by
  have h1 := (hasDerivWithinAt_iff_tendsto_slope.1 (hf)).eventually_const_lt (hd)
  have h2 : ∀ᶠ t in nhdsWithin (y) (Ioo (x₀) (y)), 0 < slope (f) (y) (t) :=
    nhdsWithin_mono (_) (fun t (ht : t ∈ Ioo (x₀) (y)) =>
      (⟨⟨hx₀.trans (ht.1.le), ht.2.le.trans (hyb)⟩, ht.2.ne⟩ : t ∈ Icc (a) (b) \ {y})) (h1)
  have := right_nhdsWithin_Ioo_neBot (hy)
  obtain ⟨t, hs, ht⟩ := (h2.and (eventually_mem_nhdsWithin)).exists
  refine ⟨t, ht, ?_⟩
  rw [slope_def_field] at hs
  by_contra hc
  have : (f (t) - f (y)) / (t - y) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (by linarith) ((sub_neg.2 (ht.2)).le)
  linarith

/-- Derivatives within `[a, b]` are derivatives within `[x, ∞)` at points of `[x₀, b)`,
`a ≤ x₀`. -/
theorem hasDerivWithinAt_Ici_of_Icc_of_le {f f' : ℝ → ℝ} {a b x₀ : ℝ} (hx₀ : a ≤ x₀)
    (hf : ∀ x ∈ Icc (a) (b), HasDerivWithinAt (f) (f' (x)) (Icc (a) (b)) (x)) :
    ∀ x ∈ Ico (x₀) (b), HasDerivWithinAt (f) (f' (x)) (Ici (x)) (x) :=
  fun x hx => hasDerivWithinAt_Ici_of_Icc (hf) (x) ⟨hx₀.trans (hx.1), hx.2⟩

/-- Barrier from above: if `φ(x₀) ≤ c` and the Prüfer right side is negative at `φ = c`, then
`φ ≤ c` on `[x₀, b]`. -/
theorem le_of_prufer_neg {ℓ c x₀ : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (1) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) (x))
    (hx₀ : x₀ ∈ Icc (P.a) (P.b)) (h₀ : φ (x₀) ≤ c)
    (hc : ∀ x ∈ Icc (P.a) (P.b), prufer (P) (1) (ℓ) (x) (c) < 0) :
    ∀ y ∈ Icc (x₀) (P.b), φ (y) ≤ c :=
  image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => c) (B' := fun _ => 0)
    (fun x hx => ((hφ (x) ⟨hx₀.1.trans (hx.1), hx.2⟩).continuousWithinAt).mono
      (Icc_subset_Icc_left (hx₀.1)))
    (hasDerivWithinAt_Ici_of_Icc_of_le (hx₀.1) (hφ)) (h₀) (fun _ => hasDerivAt_const (_) (_))
    (fun x hx e => by
      rw [e]
      exact hc (x) ⟨hx₀.1.trans (hx.1), hx.2.le⟩)

/-- Barrier from below: if `c ≤ φ(x₀)` and the Prüfer right side is positive at `φ = c`, then
`c ≤ φ` on `[x₀, b]`. -/
theorem le_of_prufer_pos {ℓ c x₀ : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (1) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) (x))
    (hx₀ : x₀ ∈ Icc (P.a) (P.b)) (h₀ : c ≤ φ (x₀))
    (hc : ∀ x ∈ Icc (P.a) (P.b), 0 < prufer (P) (1) (ℓ) (x) (c)) :
    ∀ y ∈ Icc (x₀) (P.b), c ≤ φ (y) := by
  have := image_le_of_deriv_right_lt_deriv_boundary (f := fun x => -φ (x))
    (f' := fun x => -prufer (P) (1) (ℓ) (x) (φ (x))) (B := fun _ => -c) (B' := fun _ => 0)
    (fun x hx => ((hφ (x) ⟨hx₀.1.trans (hx.1), hx.2⟩).continuousWithinAt.neg).mono
      (Icc_subset_Icc_left (hx₀.1)))
    (fun x hx => (hasDerivWithinAt_Ici_of_Icc_of_le (hx₀.1) (hφ) (x) (hx)).neg)
    (neg_le_neg (h₀)) (fun _ => hasDerivAt_const (_) (_))
    (fun x hx e => by
      rw [show φ (x) = c by linarith]
      linarith [hc (x) ⟨hx₀.1.trans (hx.1), hx.2.le⟩])
  exact fun y hy => neg_le_neg_iff.1 (this (hy))

/-- The Prüfer angle crosses multiples of `π` only upwards: if `k π ≤ φ(x₀)`, then `k π < φ` on
`(x₀, b]`. By the barrier, `k π ≤ φ`; a point `y > x₀` with `φ(y) = k π` is impossible, since
`φ'(y) = 1 / p(y) > 0` makes `φ < k π` just to the left of `y`. -/
theorem int_mul_pi_lt_of_prufer {ℓ x₀ : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (1) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) (x))
    (hx₀ : x₀ ∈ Icc (P.a) (P.b)) (k : ℤ) (hk : k * Real.pi ≤ φ (x₀)) :
    ∀ y ∈ Ioc (x₀) (P.b), k * Real.pi < φ (y) := by
  have hle := le_of_prufer_pos (hφ) (hx₀) (hk) (fun x hx => by
    rw [prufer_int_mul_pi]
    exact one_div_pos.2 (P.assumptions.p_pos (x) (hx)))
  intro y hy
  rcases (hle (y) ⟨hy.1.le, hy.2⟩).lt_or_eq with h | h
  · exact h
  · exfalso
    have hy' : y ∈ Icc (P.a) (P.b) := ⟨hx₀.1.trans (hy.1.le), hy.2⟩
    have hd := hφ (y) (hy')
    rw [← h, prufer_int_mul_pi] at hd
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_hasDerivWithinAt_pos (hd)
      (one_div_pos.2 (P.assumptions.p_pos (y) (hy'))) (hx₀.1) (hy.1) (hy.2)
    have := hle (t) ⟨ht.1.le, ht.2.le.trans (hy.2)⟩
    linarith

/-- Zeros of `sin φ`: if `0 ≤ φ(a) < π` and `N π < φ(b) ≤ (N + 1) π`, then `sin φ` has exactly `N`
zeros in `(a, b)`, the points where `φ` crosses `π, 2 π, …, N π`. -/
theorem encard_zeros_of_prufer {ℓ : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (P.a) (P.b),
      HasDerivWithinAt (φ) (prufer (P) (1) (ℓ) (x) (φ (x))) (Icc (P.a) (P.b)) (x))
    (ha₀ : 0 ≤ φ (P.a)) (haπ : φ (P.a) < Real.pi) {N : ℕ} (hN₁ : N * Real.pi < φ (P.b))
    (hN₂ : φ (P.b) ≤ (N + 1) * Real.pi) :
    {x | x ∈ Ioo (P.a) (P.b) ∧ Real.sin (φ (x)) = 0}.encard = N := by
  have hab := P.a_lt_b
  set s := Icc (P.a) (P.b) with hs_def
  have hπ := Real.pi_pos
  have hφc : ContinuousOn (φ) (s) := fun x hx => (hφ (x) (hx)).continuousWithinAt
  have hcross : ∀ x₀ ∈ s, ∀ k : ℤ, k * Real.pi ≤ φ (x₀) → ∀ y ∈ Ioc (x₀) (P.b),
      k * Real.pi < φ (y) := fun x₀ hx₀ => int_mul_pi_lt_of_prufer (hφ) (hx₀)
  -- Each multiple of `π` is reached at most once.
  have huniq : ∀ x ∈ s, ∀ x' ∈ s, ∀ k : ℤ, φ (x) = k * Real.pi → φ (x') = k * Real.pi →
      x = x' := by
    intro x hx x' hx' k h h'
    rcases lt_trichotomy (x) (x') with hlt | heq | hgt
    · have := hcross (x) (hx) (k) (h.ge) (x') ⟨hlt, hx'.2⟩
      linarith
    · exact heq
    · have := hcross (x') (hx') (k) (h'.ge) (x) ⟨hgt, hx.2⟩
      linarith
  -- Each of `π, …, N π` is reached in `(a, b)`.
  have hex : ∀ k : ℕ, ∃ x, k ∈ Icc (1) (N) → x ∈ Ioo (P.a) (P.b) ∧ φ (x) = k * Real.pi := by
    intro k
    by_cases hk : k ∈ Icc (1) (N)
    · have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      have h2 : (k : ℝ) ≤ N := by exact_mod_cast hk.2
      obtain ⟨x, hx, e⟩ := intermediate_value_Ioo (hab.le) (hφc)
        (show (k : ℝ) * Real.pi ∈ Ioo (φ (P.a)) (φ (P.b)) from
          ⟨by nlinarith, by nlinarith⟩)
      exact ⟨x, fun _ => ⟨hx, e⟩⟩
    · exact ⟨0, fun h => absurd (h) (hk)⟩
  choose g hg using hex
  have hZ : {x | x ∈ Ioo (P.a) (P.b) ∧ Real.sin (φ (x)) = 0} = g '' Icc (1) (N) := by
    ext x
    constructor
    · rintro ⟨hx, hs⟩
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (hs)
      have hx' : x ∈ s := Ioo_subset_Icc_self (hx)
      have hk1 : 1 ≤ k := by
        by_contra hc
        have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
        have := hcross (P.a) (left_mem_Icc.2 (hab.le)) (k) (by nlinarith) (x) ⟨hx.1, hx.2.le⟩
        linarith
      have hkN : k ≤ N := by
        by_contra hc
        have hk' : (N : ℝ) + 1 ≤ k := by exact_mod_cast (show (N : ℤ) + 1 ≤ k by omega)
        have := hcross (x) (hx') (k) (hk.le) (P.b) ⟨hx.2, le_rfl⟩
        nlinarith
      lift k to ℕ using (by omega)
      have hkmem : k ∈ Icc (1) (N) := ⟨by exact_mod_cast hk1, by exact_mod_cast hkN⟩
      obtain ⟨hgx, hgφ⟩ := hg (k) (hkmem)
      refine ⟨k, hkmem, huniq (g (k)) (Ioo_subset_Icc_self (hgx)) (x) (hx') (k) (?_) (?_)⟩
      · rw [hgφ]
        push_cast
        rfl
      · rw [← hk]
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨hgx, hgφ⟩ := hg (k) (hk)
      exact ⟨hgx, by rw [hgφ]; exact Real.sin_nat_mul_pi (k)⟩
  rw [hZ, InjOn.encard_image]
  · rw [← Finset.coe_Icc, encard_coe_eq_coe_finsetCard, Nat.card_Icc]
    simp
  · intro k hk k' hk' e
    have h1 := (hg (k) (hk)).2
    have h2 := (hg (k') (hk')).2
    rw [e, h2] at h1
    exact_mod_cast (mul_right_cancel₀ (hπ.ne') (h1)).symm

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
