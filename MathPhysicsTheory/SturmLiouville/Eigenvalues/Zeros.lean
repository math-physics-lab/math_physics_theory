module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Defs

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Proof of `isEigenfunction_zeros_encard`

Oscillation theorem: an eigenfunction for the `n`-th eigenvalue `λₙ` has exactly `n` zeros in
`(a, b)` (`isEigenfunction_zeros_encard_proof`). The eigenvalues `λ₀ < λ₁ < ⋯` are given as a
strictly increasing sequence whose range is the eigenvalue set.

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2
  "Properties of Sturm-Liouville Eigenvalue Problems".
-/

@[expose] public section

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

/-- Proof of `isEigenfunction_zeros_encard`: if `λ₀ < λ₁ < ⋯` are the eigenvalues of `P` in
increasing order, then an eigenfunction `Xₙ` for `λₙ` has exactly `n` zeros in `(a, b)`. -/
theorem isEigenfunction_zeros_encard_proof (P : Problem) {«λₙ» : ℕ → ℝ}
    (hmono : StrictMono («λₙ»)) (hrange : Set.range («λₙ») = eigenvalueSet (P)) {n : ℕ}
    {Xₙ : ℝ → ℝ} (hₙ : IsEigenfunction (P) («λₙ» (n)) (Xₙ)) :
    {x | x ∈ Set.Ioo (P.a) (P.b) ∧ Xₙ (x) = 0}.encard = n := by
  -- TODO: prove.
  sorry

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
