module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Defs

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Proof of `steklov_expansion`

Steklov's theorem: a twice continuously differentiable function satisfying the boundary
conditions is the sum of its Fourier series in the eigenfunctions, which converges absolutely and
uniformly on `[a, b]` (`steklov_expansion_proof`). The eigenvalues `λ₀ < λ₁ < ⋯` are given as a
strictly increasing sequence whose range is the eigenvalue set.

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2
  "Properties of Sturm-Liouville Eigenvalue Problems".
-/

@[expose] public section

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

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
  -- TODO: prove.
  sorry

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
