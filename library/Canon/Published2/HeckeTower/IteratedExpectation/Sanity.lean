/-
Tests for the conditional expectations over several strands.
-/
import Canon.Published2.HeckeTower.ConditionalExpectation.Sanity
import Canon.Published2.HeckeTower.IteratedExpectation

/-!
# Tests for the conditional expectations over several strands

The conditional expectation is the identity on the smaller algebra, linear over it on both sides,
and preserves the Ocneanu trace.
-/

namespace Published2.HeckeTower.IteratedExpectationSanity

open HeckeAlgebraB ConditionalExpectationSanity

variable {R : Type*} [CommRing R] (a b z : R) (n k : ℕ)

/-- The conditional expectation is the identity on the smaller algebra. -/
theorem iteratedExpectation_incl (x : HeckeAlgebraB R a b n) :
    iteratedExpectation a b z n k (incl a b (Nat.le_add_right n k) x) = x := by
  induction k with
  | zero => exact incl_refl_apply a b n x
  | succ k ih =>
    rw [← incl_incl a b (Nat.le_add_right n k) (Nat.le_succ _)]
    exact (congrArg _ (conditionalExpectation_incl a b z (n + k) _)).trans ih

/-- The conditional expectation is linear over the smaller algebra on both sides. -/
theorem iteratedExpectation_bimodule (x y : HeckeAlgebraB R a b (n + 1))
    (u : HeckeAlgebraB R a b (n + 1 + k)) :
    iteratedExpectation a b z (n + 1) k (incl a b (Nat.le_add_right _ k) x * u *
      incl a b (Nat.le_add_right _ k) y) = x * iteratedExpectation a b z (n + 1) k u * y := by
  have key : ∀ (m : ℕ), 0 < m → ∀ (x y : HeckeAlgebraB R a b m) (u : HeckeAlgebraB R a b (m + 1)),
      conditionalExpectation a b z m (incl a b (Nat.le_succ m) x * u * incl a b (Nat.le_succ m) y) =
        x * conditionalExpectation a b z m u * y := fun m hm => by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
    exact conditionalExpectation_bimodule a b z l
  induction k with
  | zero => simp [iteratedExpectation, incl_refl_apply]
  | succ k ih =>
    rw [← incl_incl a b (Nat.le_add_right (n + 1) k) (Nat.le_succ _),
      ← incl_incl a b (Nat.le_add_right (n + 1) k) (Nat.le_succ _)]
    exact (congrArg _ (key _ (by omega) _ _ _)).trans (ih _)

/-- The Ocneanu trace with parameter `z` of the larger algebra is that of the smaller one composed
with the conditional expectation. -/
theorem ocneanuTrace_iteratedExpectation (u : HeckeAlgebraB R a b (n + 1 + k)) :
    ocneanuTrace a b z (n + 1) (iteratedExpectation a b z (n + 1) k u) =
      ocneanuTrace a b z (n + 1 + k) u := by
  have key : ∀ (m : ℕ), 0 < m → ∀ u : HeckeAlgebraB R a b (m + 1),
      ocneanuTrace a b z m (conditionalExpectation a b z m u) = ocneanuTrace a b z (m + 1) u :=
    fun m hm => by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
      exact ocneanuTrace_conditionalExpectation a b z l
  induction k with
  | zero => rfl
  | succ k ih => exact (ih _).trans (key (n + 1 + k) (by omega) u)

/-- From three strands to one, with the parameter `2`, the value on the product of the two
generators is `4`. -/
theorem iteratedExpectation_T_mul_T :
    iteratedExpectation (0 : ℤ) 1 2 1 2 (T 0 1 (n := 3) 0 * T 0 1 (n := 3) 1) =
      algebraMap ℤ _ 4 := by
  have h := conditionalExpectation_mid (0 : ℤ) 1 2 1 (T 0 1 (n := 2) 0) 1
  rw [incl_T, map_one, mul_one, mul_one] at h
  refine (congrArg (conditionalExpectation 0 1 2 1) h).trans ((map_smul _ (2 : ℤ) _).trans ?_)
  refine (congrArg ((2 : ℤ) • ·) (conditionalExpectation_T_last (0 : ℤ) 1 2 0).1).trans ?_
  rw [eq_intCast, eq_intCast, zsmul_eq_mul]
  norm_num

end Published2.HeckeTower.IteratedExpectationSanity
