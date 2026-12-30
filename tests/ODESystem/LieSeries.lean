import MathPhysicsTheory

/-! Tests for `MathPhysicsTheory.ODESystem.LieSeries`. -/

open MathPhysicsTheory

/-- For `x' = x²`: `Dᵏ x = k! xᵏ⁺¹`. -/
lemma lieOperator_sq_iterate (k : ℕ) :
    (lieOperator (fun x : ℂ => x ^ 2))^[k] (id) = fun x => (k.factorial : ℂ) * x ^ (k + 1) := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    ext x
    rw [Function.iterate_succ_apply', ih]
    simp only [lieOperator, fderiv_eq_smul_deriv]
    rw [deriv_const_mul_field, deriv_pow_field]
    simp only [smul_eq_mul, Nat.factorial_succ]
    push_cast
    ring

/-- For `x' = x²` the Lie series sums to `x(t) = c / (1 - c t)` when `|c t| < 1`. -/
example (c t : ℂ) (h : ‖c * t‖ < 1) :
    lieSeries (fun x : ℂ => x ^ 2) (id) (t) (c) = c / (1 - c * t) := by
  have hk (k : ℕ) :
      (t ^ k / (k.factorial : ℂ)) • ((k.factorial : ℂ) * c ^ (k + 1)) = c * (c * t) ^ k := by
    have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simp only [smul_eq_mul]
    field_simp
    ring
  simp only [lieSeries, lieOperator_sq_iterate, hk]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (h), div_eq_mul_inv]

/-- For `x' = y`, `y' = -x`: `D x = y`. -/
example : lieOperator (fun z : ℂ × ℂ => (z.2, -z.1)) (Prod.fst) = Prod.snd := by
  ext z
  simp [lieOperator, fderiv_fst]
