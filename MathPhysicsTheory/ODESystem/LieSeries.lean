module

public import Mathlib

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# The Lie operator and Lie series

The Lie operator `D` of a vector field `f` and the Lie series `e^{tD} g`, which gives the solution
of the first-order system `z' = f(z)`.
-/

@[expose] public section

open scoped Nat Topology

namespace MathPhysicsTheory

variable {E G : Type*} [NormedAddCommGroup (E)] [NormedSpace (ℂ) (E)]
  [NormedAddCommGroup (G)] [NormedSpace (ℂ) (G)]

/-- The Lie operator `D = ∑ᵢ fᵢ(z) ∂/∂zᵢ` of a vector field `f`: `(D g)(z)` is the derivative of
`g` at `z` in the direction `f z`. -/
noncomputable def lieOperator (f : E → E) (g : E → G) : E → G :=
  fun z => fderiv (ℂ) (g) (z) (f (z))

/-- The Lie series `(e^{tD} g)(c) = ∑ₖ tᵏ / k! • (Dᵏ g)(c)`, where `D = lieOperator f`.
It is `0` where the series does not converge. -/
noncomputable def lieSeries (f : E → E) (g : E → G) (t : ℂ) (c : E) : G :=
  ∑' k : ℕ, (t ^ k / (k ! : ℂ)) • (lieOperator (f))^[k] (g) (c)

/-- `D` is the derivative along solutions of `z' = f(z)`: `d/dt g(z(t)) = (D g)(z(t))`. -/
theorem hasDerivAt_comp_lieOperator {f : E → E} {g : E → G} {z : ℂ → E} {t : ℂ}
    (hz : HasDerivAt (z) (f (z (t))) (t)) (hg : DifferentiableAt (ℂ) (g) (z (t))) :
    HasDerivAt (fun s => g (z (s))) (lieOperator (f) (g) (z (t))) (t) := by
  sorry

/-- `dᵏ/dtᵏ g(z(t)) = (Dᵏ g)(z(t))` along solutions of `z' = f(z)`. -/
theorem iteratedDeriv_comp_eq_lieOperator_iterate [CompleteSpace (E)] [CompleteSpace (G)]
    {f : E → E} {g : E → G} {z : ℂ → E} {t₀ : ℂ}
    (hf : AnalyticAt (ℂ) (f) (z (t₀))) (hg : AnalyticAt (ℂ) (g) (z (t₀)))
    (hz : ∀ᶠ t in 𝓝 (t₀), HasDerivAt (z) (f (z (t))) (t)) (k : ℕ) :
    iteratedDeriv (k) (fun t => g (z (t))) (t₀) = (lieOperator (f))^[k] (g) (z (t₀)) := by
  sorry

/-- The Lie series of the identity, `z(t) = e^{tD} z |_{z = c}`, solves `z' = f(z)` near `0`. -/
theorem hasDerivAt_lieSeries_id [CompleteSpace (E)] {f : E → E} {c : E}
    (hf : AnalyticAt (ℂ) (f) (c)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt (fun s => lieSeries (f) (id) (s) (c))
      (f (lieSeries (f) (id) (t) (c))) (t) := by
  sorry

/-- `(e^{tD} g)(c) = g(z(t))` near `0`, where `z(t) = e^{tD} z |_{z = c}`. -/
theorem lieSeries_eq_comp_lieSeries_id [CompleteSpace (E)] [CompleteSpace (G)]
    {f : E → E} {g : E → G} {c : E}
    (hf : AnalyticAt (ℂ) (f) (c)) (hg : AnalyticAt (ℂ) (g) (c)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), lieSeries (f) (g) (t) (c) = g (lieSeries (f) (id) (t) (c)) := by
  sorry

end MathPhysicsTheory

end
