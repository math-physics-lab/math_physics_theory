module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Defs

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Proof of `isEigenfunction_proportional`

Each eigenvalue corresponds to a single eigenfunction, up to a constant factor
(`isEigenfunction_proportional_proof`).

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2
  "Properties of Sturm-Liouville Eigenvalue Problems".
-/

@[expose] public section

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

/-- Proof of `isEigenfunction_proportional`: two eigenfunctions `Xₙ`, `Yₙ` for the same
eigenvalue `λₙ` are proportional on `[a, b]`. -/
theorem isEigenfunction_proportional_proof (P : Problem) {«λₙ» : ℝ} {Xₙ Yₙ : ℝ → ℝ}
    (hX : IsEigenfunction (P) («λₙ») (Xₙ)) (hY : IsEigenfunction (P) («λₙ») (Yₙ)) :
    ∃ c : ℝ, ∀ x ∈ Set.Icc (P.a) (P.b), Yₙ (x) = c * Xₙ (x) := by
  -- TODO: prove.
  sorry

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
