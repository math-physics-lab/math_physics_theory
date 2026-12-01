module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Defs
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.ExistsSeq
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Orthogonal
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Proportional
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Steklov
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Zeros

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Eigenvalues of Sturm-Liouville problems

A number `λ` is an eigenvalue of a Sturm-Liouville problem if the problem has a solution `X` that
is not identically zero on `[a, b]`, and such an `X` is an eigenfunction for `λ`.

- the eigenvalues form a countable set of real numbers
  `0 ≤ λ₀ < λ₁ < ⋯` with `λₙ → +∞` (`exists_eigenvalue_seq`).
- eigenfunctions for different eigenvalues are orthogonal on `[a, b]` with weight `w`
  (`isEigenfunction_orthogonal`).
- each eigenvalue corresponds to a single eigenfunction, up to a constant factor
  (`isEigenfunction_proportional`).
- an eigenfunction for the `n`-th eigenvalue `λₙ` has exactly `n` zeros in `(a, b)`
  (`isEigenfunction_zeros_encard`).
- Steklov's theorem: a twice continuously differentiable function satisfying the boundary
  conditions is the sum of its Fourier series in the eigenfunctions, which converges absolutely
  and uniformly on `[a, b]` (`steklov_expansion`).

## Example

For the Dirichlet problem `y'' = -λ y` on `[0, π]` with `y(0) = 0`, `y(π) = 0` (`dirichlet` from
`MathPhysicsTheory.SturmLiouville.Problem`), `sin` is an eigenfunction for `λ = 1`: it solves the
problem and is nonzero at `π / 2`.

```lean
example : Eigenvalues.IsEigenvalue (dirichlet) (1) :=
  ⟨Real.sin, ⟨⟨⟨Real.contDiff_sin.contDiffOn, by
    simp [dirichlet, Operator.apply, Dirichlet.Operator.satisfies_iff]⟩, by
    simp [dirichlet, Dirichlet.Operator.satisfies_iff]⟩, Real.pi / 2,
    ⟨by positivity, half_le_self (Real.pi_pos.le)⟩, by simp⟩⟩
```

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.1
  "Sturm-Liouville Operators".
-/

@[expose] public section

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

/-- The eigenvalues of `P` form a sequence `0 ≤ λ₀ < λ₁ < ⋯` with `λₙ → +∞`. -/
theorem exists_eigenvalue_seq (P : Problem) :
    ∃ «λₙ» : ℕ → ℝ, StrictMono («λₙ») ∧ 0 ≤ «λₙ» (0) ∧
      Filter.Tendsto («λₙ») (Filter.atTop) (Filter.atTop) ∧
      Set.range («λₙ») = eigenvalueSet (P) :=
  exists_eigenvalue_seq_proof (P)

/-- The eigenvalues of `P` in increasing order, `λ₀ < λ₁ < ⋯`. -/
noncomputable def eigenvalues (P : Problem) : ℕ → ℝ :=
  Classical.choose (exists_eigenvalue_seq (P))

/-- Each eigenvalue `λₙ` corresponds to a single eigenfunction, up to a constant factor: two
eigenfunctions `Xₙ`, `Yₙ` for `λₙ` are proportional on `[a, b]`. -/
theorem isEigenfunction_proportional (P : Problem) {«λₙ» : ℝ} {Xₙ Yₙ : ℝ → ℝ}
    (hX : IsEigenfunction (P) («λₙ») (Xₙ)) (hY : IsEigenfunction (P) («λₙ») (Yₙ)) :
    ∃ c : ℝ, ∀ x ∈ Set.Icc (P.a) (P.b), Yₙ (x) = c * Xₙ (x) :=
  isEigenfunction_proportional_proof (P) (hX) (hY)

/-- Oscillation theorem: if `λ₀ < λ₁ < ⋯` are the eigenvalues of `P` in increasing order, then an
eigenfunction `Xₙ` for `λₙ` has exactly `n` zeros in `(a, b)`. -/
theorem isEigenfunction_zeros_encard (P : Problem) {n : ℕ} {Xₙ : ℝ → ℝ}
    (hₙ : IsEigenfunction (P) (eigenvalues (P) (n)) (Xₙ)) :
    {x | x ∈ Set.Ioo (P.a) (P.b) ∧ Xₙ (x) = 0}.encard = n :=
  isEigenfunction_zeros_encard_proof (P) ((Classical.choose_spec (exists_eigenvalue_seq (P))).1)
    ((Classical.choose_spec (exists_eigenvalue_seq (P))).2.2.2) (hₙ)

/-- Eigenfunctions `Xₙ`, `Xₘ` for different eigenvalues `λₙ ≠ λₘ` are orthogonal on `[a, b]`
with weight `w`: `∫ₐᵇ Xₙ(x) Xₘ(x) w(x) dx = 0`. -/
theorem isEigenfunction_orthogonal (P : Problem) {«λₙ» «λₘ» : ℝ} {Xₙ Xₘ : ℝ → ℝ}
    (hₙ : IsEigenfunction (P) («λₙ») (Xₙ)) (hₘ : IsEigenfunction (P) («λₘ») (Xₘ))
    (hne : «λₙ» ≠ «λₘ») :
    ∫ x in (P.a)..(P.b), Xₙ (x) * Xₘ (x) * P.w (x) = 0 :=
  isEigenfunction_orthogonal_proof (P) (hₙ) (hₘ) (hne)

/-- Steklov's theorem: let `λ₀ < λ₁ < ⋯` be the eigenvalues of `P` in increasing order and `Xₙ`
an eigenfunction for `λₙ`. If `f` is twice continuously differentiable on `[a, b]` and satisfies
the boundary conditions, then its Fourier series `∑ₙ cₙ Xₙ` converges to `f` absolutely and
uniformly on `[a, b]`. -/
theorem steklov_expansion (P : Problem) {Xₙ : ℕ → ℝ → ℝ}
    (hₙ : ∀ n, IsEigenfunction (P) (eigenvalues (P) (n)) (Xₙ (n))) {f : ℝ → ℝ}
    (hf : ContDiffOn (ℝ) (2) (f) (Set.Icc (P.a) (P.b)))
    (hBa : P.Ba.Satisfies (Set.Icc (P.a) (P.b)) (0) (f))
    (hBb : P.Bb.Satisfies (Set.Icc (P.a) (P.b)) (0) (f)) :
    (∀ x ∈ Set.Icc (P.a) (P.b),
      Summable (fun n => |fourierCoeff (P) (Xₙ (n)) (f) * Xₙ (n) (x)|)) ∧
    TendstoUniformlyOn
      (fun N x => ∑ n ∈ Finset.range (N), fourierCoeff (P) (Xₙ (n)) (f) * Xₙ (n) (x))
      (f) (Filter.atTop) (Set.Icc (P.a) (P.b)) :=
  steklov_expansion_proof (P) ((Classical.choose_spec (exists_eigenvalue_seq (P))).1)
    ((Classical.choose_spec (exists_eigenvalue_seq (P))).2.2.2) (hₙ) (hf) (hBa) (hBb)

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
