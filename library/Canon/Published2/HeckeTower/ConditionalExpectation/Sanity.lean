/-
Tests for the conditional expectations of the tower of Hecke algebras of type A.
-/
import Canon.Hecke.OcneanuTrace
import Canon.Lemmas.Hecke.TowerInjective
import Canon.Published2.HeckeTower.ConditionalExpectation

/-!
# Tests for the conditional expectations of the tower of Hecke algebras

The conditional expectation is linear over the smaller algebra on both sides, preserves the Ocneanu
trace and is no homomorphism.  Some of its values are computed.
-/

namespace Published2.HeckeTower.ConditionalExpectationSanity

open HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b z : R) (n : ℕ)

/-- The conditional expectation is the identity on the smaller algebra. -/
theorem conditionalExpectation_incl (x : HeckeAlgebraB R a b n) :
    conditionalExpectation a b z n (incl a b (Nat.le_succ n) x) = x :=
  (Classical.choose_spec (existsUnique_conditionalExpectation a b z n).exists).1 x

/-- The conditional expectation replaces the last generator by the parameter. -/
theorem conditionalExpectation_mid (x y : HeckeAlgebraB R a b (n + 1)) :
    conditionalExpectation a b z (n + 1) (incl a b (Nat.le_succ (n + 1)) x *
      T a b (n := n + 2) (Fin.last n) * incl a b (Nat.le_succ (n + 1)) y) = z • (x * y) :=
  (Classical.choose_spec (existsUnique_conditionalExpectation a b z (n + 1)).exists).2 x y
    (Fin.last n) rfl

/-- It is the only linear map with these two properties. -/
theorem eq_conditionalExpectation
    (E : HeckeAlgebraB R a b (n + 2) →ₗ[R] HeckeAlgebraB R a b (n + 1))
    (h : ∀ x, E (incl a b (Nat.le_succ (n + 1)) x) = x)
    (h' : ∀ x y, E (incl a b (Nat.le_succ (n + 1)) x * T a b (n := n + 2) (Fin.last n) *
      incl a b (Nat.le_succ (n + 1)) y) = z • (x * y)) :
    E = conditionalExpectation a b z (n + 1) :=
  (existsUnique_conditionalExpectation a b z (n + 1)).unique
    ⟨h, fun x y i hi => by
      obtain rfl : i = Fin.last n := Fin.ext (Nat.succ.inj hi)
      exact h' x y⟩
    (Classical.choose_spec (existsUnique_conditionalExpectation a b z (n + 1)).exists)

/-- The value on the last generator is `z`, and on its square `a z + b`. -/
theorem conditionalExpectation_T_last :
    conditionalExpectation a b z (n + 1) (T a b (n := n + 2) (Fin.last n)) = algebraMap R _ z ∧
      conditionalExpectation a b z (n + 1)
        (T a b (n := n + 2) (Fin.last n) * T a b (n := n + 2) (Fin.last n)) =
          algebraMap R _ (a * z + b) := by
  have h := conditionalExpectation_mid a b z n 1 1
  rw [map_one, one_mul, mul_one, mul_one] at h
  have h1 : conditionalExpectation a b z (n + 1) (algebraMap R _ b) = algebraMap R _ b := by
    rw [← AlgHom.commutes (incl a b (Nat.le_succ (n + 1)))]
    exact conditionalExpectation_incl a b z (n + 1) _
  refine ⟨h.trans (Algebra.algebraMap_eq_smul_one z).symm, ?_⟩
  rw [T_mul_self, map_add, map_smul, h, h1, map_add, map_mul, Algebra.algebraMap_eq_smul_one z,
    ← Algebra.smul_def]

/-- On three strands, the value on `T₀ T₁ T₀` is `z (a T₀ + b)`. -/
theorem conditionalExpectation_braid :
    conditionalExpectation a b z 2 (T a b (n := 3) 0 * T a b (n := 3) 1 * T a b (n := 3) 0) =
      z • (a • T a b (n := 2) 0 + algebraMap R _ b) := by
  have h := conditionalExpectation_mid a b z 1 (T a b (n := 2) 0) (T a b (n := 2) 0)
  rw [T_mul_self] at h
  have h0 : incl a b (Nat.le_succ 2) (T a b (n := 2) 0) = T a b (n := 3) 0 :=
    incl_T a b _ _
  rw [h0] at h
  exact h

/-- The conditional expectation is linear over the smaller algebra on both sides. -/
theorem conditionalExpectation_bimodule (x y : HeckeAlgebraB R a b (n + 1))
    (u : HeckeAlgebraB R a b (n + 2)) :
    conditionalExpectation a b z (n + 1) (incl a b (Nat.le_succ (n + 1)) x * u *
      incl a b (Nat.le_succ (n + 1)) y) = x * conditionalExpectation a b z (n + 1) u * y := by
  induction u using Induced.induction_up with
  | hup v =>
    have h := conditionalExpectation_incl a b z (n + 1) (x * v * y)
    rw [map_mul (incl a b (Nat.le_succ (n + 1))), map_mul (incl a b (Nat.le_succ (n + 1)))] at h
    exact h.trans (congrArg (x * · * y) (conditionalExpectation_incl a b z (n + 1) v).symm)
  | hmid v w =>
    have h := conditionalExpectation_mid a b z n (x * v) (w * y)
    have h' := conditionalExpectation_mid a b z n v w
    rw [map_mul (incl a b (Nat.le_succ (n + 1))), map_mul (incl a b (Nat.le_succ (n + 1)))] at h
    rw [Induced.gen_of_lt (Nat.lt_succ_self n)]
    refine Eq.trans (congrArg _ ?_) (h.trans (Eq.trans ?_ (congrArg (x * · * y) h').symm))
    · simp only [mul_assoc]
      rfl
    · simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
  | hadd v w hv hw => simp only [mul_add, add_mul, map_add, hv, hw]

/-- The Ocneanu trace with parameter `z` of the larger algebra is that of the smaller one composed
with the conditional expectation. -/
theorem ocneanuTrace_conditionalExpectation (u : HeckeAlgebraB R a b (n + 2)) :
    ocneanuTrace a b z (n + 1) (conditionalExpectation a b z (n + 1) u) =
      ocneanuTrace a b z (n + 2) u := by
  have h : IsOcneanuTrace a b z (ocneanuTrace a b z) :=
    Classical.choose_spec (exists_isOcneanuTrace a b z)
  induction u using Induced.induction_up with
  | hup v =>
    rw [Induced.up, conditionalExpectation_incl, h.map_incl]
  | hmid v w =>
    rw [Induced.gen_of_lt (Nat.lt_succ_self n)]
    exact (congrArg _ (conditionalExpectation_mid a b z n v w)).trans
      ((map_smul _ z _).trans (h.markov n v w).symm)
  | hadd v w hv hw => rw [map_add, map_add, map_add, hv, hw]

/-- The conditional expectation is no homomorphism of rings: at `a = 0`, `b = 1` and `z = 0` it
sends the last generator to `0` and its square to `1`. -/
theorem conditionalExpectation_not_multiplicative :
    conditionalExpectation (0 : ℤ) 1 0 1 (T 0 1 (n := 2) 0 * T 0 1 (n := 2) 0) ≠
      conditionalExpectation (0 : ℤ) 1 0 1 (T 0 1 (n := 2) 0) *
        conditionalExpectation (0 : ℤ) 1 0 1 (T 0 1 (n := 2) 0) := by
  have h := conditionalExpectation_T_last (0 : ℤ) 1 0 0
  intro h'
  have h1 := (h.2.symm.trans h').trans (congrArg₂ (· * ·) h.1 h.1)
  rw [← map_mul] at h1
  exact absurd (algebraMap_injective (0 : ℤ) 1 1 h1) (by decide)

end Published2.HeckeTower.ConditionalExpectationSanity
