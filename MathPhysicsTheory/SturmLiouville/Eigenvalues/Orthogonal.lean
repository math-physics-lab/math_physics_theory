module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.SolutionPair

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Proof of `isEigenfunction_orthogonal`

Eigenfunctions for different eigenvalues are orthogonal on `[a, b]` with weight `w`
(`isEigenfunction_orthogonal_proof`). The proof:

* an eigenfunction `X` for `λ` gives the solution pair `(X, p X')` with the boundary conditions
  (`isSolutionPair_of_isSolution`);
* for two such pairs `(u₁, v₁)`, `(u₂, v₂)` with `λₙ ≠ λₘ`, the Wronskian `W = u₁ v₂ - u₂ v₁` has
  `W' = (λₙ - λₘ) w u₁ u₂` and vanishes at `a` and `b` by the boundary conditions
  (`SatisfiesBCa.wronskian`, `SatisfiesBCb.wronskian`), so `∫ₐᵇ w u₁ u₂ = 0` by the fundamental
  theorem of calculus (`IsSolutionPair.integral_mul_eq_zero`).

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
  obtain ⟨hpₙ, haₙ, hbₙ⟩ := isSolutionPair_of_isSolution (hₙ.1)
  obtain ⟨hpₘ, haₘ, hbₘ⟩ := isSolutionPair_of_isSolution (hₘ.1)
  rw [← hpₙ.integral_mul_eq_zero (hpₘ) (haₙ) (haₘ) (hbₙ) (hbₘ) (hne)]
  exact intervalIntegral.integral_congr (fun x _ => by ring)

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
