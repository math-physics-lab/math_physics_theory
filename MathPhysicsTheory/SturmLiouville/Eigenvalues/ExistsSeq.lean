module

public import Mathlib
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Discrete
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Infinite
public import MathPhysicsTheory.SturmLiouville.Eigenvalues.Nonneg

-- Linter: requires function arguments to be written in parentheses, `f (x)`.
import MathPhysicsTheory.Linter.ArgParens

/-!
# Proof of `exists_eigenvalue_seq`

The eigenvalues of a Sturm-Liouville problem form a sequence `0 ≤ λ₀ < λ₁ < ⋯` with `λₙ → +∞`
(`exists_eigenvalue_seq_proof`). The proof combines:

* every eigenvalue is nonnegative (`eigenvalue_nonneg`);
* below any bound there are only finitely many eigenvalues (`finite_eigenvalueSet_inter_Iic`);
* there are infinitely many eigenvalues (`eigenvalueSet_infinite`);
* a set of reals with these properties is the range of a strictly increasing sequence tending to
  `+∞` (`exists_strictMono_of_finite_inter_Iic`).

## References

* R. L. Herman, *Introduction to Partial Differential Equations*, §4.2
  "Properties of Sturm-Liouville Eigenvalue Problems".
-/

@[expose] public section

open Set

namespace MathPhysicsTheory.SturmLiouville.Eigenvalues

/-- An infinite set `E` of reals with finitely many elements in each `(-∞, M]` is the range of a
strictly increasing sequence tending to `+∞`: `E` is order-isomorphic to `ℕ`, and the sequence is
the inverse isomorphism. If `E ⊆ [0, ∞)`, the sequence starts at a nonnegative value. -/
theorem exists_strictMono_of_finite_inter_Iic {E : Set (ℝ)} (hnonneg : ∀ μ ∈ E, 0 ≤ μ)
    (hfin : ∀ M, (E ∩ Iic (M)).Finite) (hinf : E.Infinite) :
    ∃ «λₙ» : ℕ → ℝ, StrictMono («λₙ») ∧ 0 ≤ «λₙ» (0) ∧
      Filter.Tendsto («λₙ») (Filter.atTop) (Filter.atTop) ∧ range («λₙ») = E := by
  let : LocallyFiniteOrder (E) := LocallyFiniteOrder.ofFiniteIcc (fun _ y =>
    ((hfin (y)).preimage (Subtype.val_injective.injOn)).subset (fun z hz => ⟨z.2, hz.2⟩))
  let : SuccOrder (E) := LinearLocallyFiniteOrder.succOrder (E)
  let : PredOrder (E) := LinearLocallyFiniteOrder.predOrder (E)
  have : NoMaxOrder (E) := ⟨fun x => by
    by_contra h
    push Not at h
    exact hinf ((hfin (x)).subset (fun y hy => ⟨hy, h ⟨y, hy⟩⟩))⟩
  -- The least element is the bottom element.
  obtain ⟨e₀, he₀⟩ := hinf.nonempty
  obtain ⟨m, hm, hmin⟩ := exists_min_image (E ∩ Iic (e₀)) (id) (hfin (e₀))
    ⟨e₀, he₀, mem_Iic.2 (le_rfl)⟩
  have hbot : ∀ y : E, (⟨m, hm.1⟩ : E) ≤ y := fun y => by
    rcases le_or_gt (y.1) (e₀) with h | h
    · exact hmin (y) ⟨y.2, h⟩
    · exact Subtype.mk_le_mk.2 (hm.2.trans (h.le))
  let : OrderBot (E) := { bot := ⟨m, hm.1⟩, bot_le := hbot }
  let e : E ≃o ℕ := orderIsoNatOfLinearSuccPredArch
  have hmono : StrictMono (fun n => (e.symm (n) : ℝ)) :=
    (Subtype.strictMono_coe (_)).comp (e.symm.strictMono)
  refine ⟨fun n => e.symm (n), hmono, hnonneg (_) ((e.symm (0)).2), ?_, ?_⟩
  · refine Filter.tendsto_atTop.2 (fun M => ?_)
    rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite]
    exact ((hfin (M)).preimage (hmono.injective.injOn)).subset (fun n hn =>
      ⟨(e.symm (n)).2, (not_le.1 (hn)).le⟩)
  · ext x
    exact ⟨by rintro ⟨n, rfl⟩; exact (e.symm (n)).2, fun h => ⟨e ⟨x, h⟩, by simp⟩⟩

/-- Proof of `exists_eigenvalue_seq`: the eigenvalues of `P` form a sequence
`0 ≤ λ₀ < λ₁ < ⋯` with `λₙ → +∞`. -/
theorem exists_eigenvalue_seq_proof (P : Problem) :
    ∃ «λₙ» : ℕ → ℝ, StrictMono («λₙ») ∧ 0 ≤ «λₙ» (0) ∧
      Filter.Tendsto («λₙ») (Filter.atTop) (Filter.atTop) ∧
      range («λₙ») = eigenvalueSet (P) :=
  exists_strictMono_of_finite_inter_Iic (fun _ hμ => eigenvalue_nonneg (hμ))
    (finite_eigenvalueSet_inter_Iic (P)) (eigenvalueSet_infinite (P))

end MathPhysicsTheory.SturmLiouville.Eigenvalues

end
