module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Uniqueness

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Proof of `isEigenfunction_proportional`

Each eigenvalue corresponds to a single eigenfunction, up to a constant factor
(`isEigenfunction_proportional_proof`).

An eigenfunction `X` gives the solution pair `(X, p X')` with the boundary condition at `a`
(`isSolutionPair_of_isSolution`). Its initial values are not both zero, since otherwise the pair
vanishes on `[a, b]` (`IsSolutionPair.eq_zero_of_eq_zero`). Two such pairs for the same eigenvalue
are proportional on `[a, b]` (`IsSolutionPair.eq_mul_of_satisfiesBCa`).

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
  obtain ⟨hXs, x₀, hx₀, hX₀⟩ := hX
  obtain ⟨hX₁, hXa, -⟩ := isSolutionPair_of_isSolution (hXs)
  obtain ⟨hY₁, hYa, -⟩ := isSolutionPair_of_isSolution (hY.1)
  have hne : Xₙ (P.a) ≠ 0 ∨
      P.L.p (P.a) * derivWithin (Xₙ) (Set.Icc (P.a) (P.b)) (P.a) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hX₀ ((hX₁.eq_zero_of_eq_zero (hc.1) (hc.2) (x₀) (hx₀)).1)
  obtain ⟨c, hc⟩ := hY₁.eq_mul_of_satisfiesBCa (hX₁) (hYa) (hXa) (hne)
  exact ⟨c, fun x hx => (hc (x) (hx)).1⟩

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
