import Canon.RingTheory.ClusterAlgebra.FiniteType

namespace CartanMatrix.RankTwo.FiniteTypeFurtherChecks

open Matrix

/-- At `(b, c) = (0, 1)`: `(s₁ s₂)² = [[1, 0], [-2, 1]]`, where `s₁ s₂ = [[-1, 0], [1, -1]]`.
See more: Fomin–Zelevinsky, Cluster algebras I, §6, unnumbered, p. 21.
Catalogue: qt-def-real-root. -/
theorem simpleReflection_mul_sq_zero_one :
    (((simpleReflection 0 1 0 * simpleReflection 0 1 1) ^ 2 : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -2, 1] := by
  decide

/-- At `(b, c) = (0, 1)`: `((s₁ s₂)²)ⁿ = [[1, 0], [-2n, 1]]` for every `n`.
See more: Fomin–Zelevinsky, Cluster algebras I, §6, unnumbered, p. 21.
Catalogue: qt-def-real-root. -/
theorem simpleReflection_mul_sq_pow_zero_one (n : ℕ) :
    ((((simpleReflection 0 1 0 * simpleReflection 0 1 1) ^ 2) ^ n : GL (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -2 * (n : ℤ), 1] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, pow_zero, Fin.zero_eta, Fin.mk_one, Units.val_one, one_apply_eq,
        Nat.reduceAdd, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne,
        Int.reduceNeg, CharP.cast_eq_zero, mul_zero, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one]
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih, simpleReflection_mul_sq_zero_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Int.reduceNeg, neg_mul, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply,
        of_apply, cons_val', cons_val_fin_one, cons_val_zero, cons_val_one, Fin.sum_univ_two,
        mul_one, mul_neg, zero_mul, neg_zero, add_zero, mul_zero, one_mul, zero_add, Nat.cast_add,
        Nat.cast_one]
    ring

/-- At `(b, c) = (0, 1)`, a pair that the source excludes (there `b = 0` but `c ≠ 0`), the
product `s₁ s₂` of the simple reflections has infinite order: `W` is infinite with `bc = 0`.
See more: Fomin–Zelevinsky, Cluster algebras I, §6, unnumbered, p. 21.
Catalogue: qt-def-real-root. -/
theorem not_isOfFinOrder_simpleReflection_mul_zero_one :
    ¬ IsOfFinOrder (simpleReflection 0 1 0 * simpleReflection 0 1 1) := by
  intro h
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 : ((simpleReflection 0 1 0 * simpleReflection 0 1 1) ^ 2) ^ n = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  have h3 := congrArg (fun g : GL (Fin 2) ℤ => (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) h2
  simp only [simpleReflection_mul_sq_pow_zero_one, Units.val_one, Int.reduceNeg, neg_mul,
    Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, ne_eq,
    one_ne_zero, not_false_eq_true, one_apply_ne, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
    Int.natCast_eq_zero, false_or] at h3
  omega

end CartanMatrix.RankTwo.FiniteTypeFurtherChecks
