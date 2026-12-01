module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Defs

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Proof of `isEigenfunction_orthogonal`

Eigenfunctions for different eigenvalues are orthogonal on `[a, b]` with weight `w`
(`isEigenfunction_orthogonal_proof`).

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2.3
  "Orthogonality and Reality".
-/

@[expose] public section

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

/-- Proof of `isEigenfunction_orthogonal`: eigenfunctions `Xₙ`, `Xₘ` for different eigenvalues
`λₙ ≠ λₘ` are orthogonal on `[a, b]` with weight `w`. -/
theorem isEigenfunction_orthogonal_proof (P : Problem) {«λₙ» «λₘ» : ℝ} {Xₙ Xₘ : ℝ → ℝ}
    (hₙ : IsEigenfunction (P) («λₙ») (Xₙ)) (hₘ : IsEigenfunction (P) («λₘ») (Xₘ))
    (hne : «λₙ» ≠ «λₘ») :
    ∫ x in (P.a)..(P.b), Xₙ (x) * Xₘ (x) * P.w (x) = 0 := by
  -- TODO: prove.
  sorry

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
