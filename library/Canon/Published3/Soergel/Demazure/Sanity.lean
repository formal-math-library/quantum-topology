import Canon.Lemmas.RepresentationTheory.Soergel.RankTwo
import Canon.Published3.Soergel.Demazure
import Canon.RingTheory.NilHecke.Schubert.Calculus

/-!
# Tests for the Demazure operator

* Every polynomial is `p = ½ (p + s p) + α_s ∂_s(p)`, and `∂_s(a + α_s b) = b` for polynomials `a`
  and `b` fixed by `s`.
* On a linear form the value is half the pairing with the coroot; on the root it is `1`.
* The kernel consists of the fixed polynomials, and there is a twisted Leibniz rule.
* The degree falls by two.
* For `A₂` on `ℚ³` a polynomial of Libedinsky's text is computed, and twice the operator is the
  negative of the divided difference of neighbouring variables.
* The operator is not linear over the polynomials.
-/

namespace Published3

namespace Soergel

namespace DemazureTests

open MvPolynomial _root_.Soergel

variable {k : Type} [Field k] [NeZero (2 : k)] {n : ℕ} {B : Type*} {W : CoxeterMatrix B}
  (P : W.Realization k (Fin n → k)) (s : B)

/-- Every polynomial is the sum of its average and of the root times its Demazure operator. -/
theorem average_add_rootPoly_mul_demazure (p : MvPolynomial (Fin n) k) :
    (C 2⁻¹ * (p + rootReflection k P s p) +
      rootPoly k P s * (demazure k P s p : MvPolynomial (Fin n) k)) = p := by
  have h := two_mul_rootPoly_mul_demazure k P s p
  have h2 : (C 2⁻¹ : MvPolynomial (Fin n) k) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  linear_combination C 2⁻¹ * h + (p - rootPoly k P s * demazure k P s p) * h2

/-- The Demazure operator is the coefficient of the root over the fixed polynomials. -/
theorem demazure_add_rootPoly_mul (a b : fixedPoly (rootReflection k P s)) :
    demazure k P s (a + rootPoly k P s * b) = b := by
  refine Subtype.ext (two_mul_rootPoly_cancel k P s ?_)
  have ha : rootReflection k P s a = a := a.2
  have hb : rootReflection k P s b = b := b.2
  rw [two_mul_rootPoly_mul_demazure, map_add, map_mul, rootReflection_rootPoly, ha, hb]
  ring

/-- On the root the value is `1`. -/
theorem demazure_rootPoly : demazure k P s (rootPoly k P s) = 1 := by
  have h := demazure_add_rootPoly_mul P s 0 1
  rwa [ZeroMemClass.coe_zero, zero_add, OneMemClass.coe_one, mul_one] at h

/-- On a coordinate function the value is half the coordinate of the coroot. -/
theorem demazure_X (j : Fin n) :
    (demazure k P s (X j) : MvPolynomial (Fin n) k) = C (P.coroot s j / 2) := by
  refine two_mul_rootPoly_cancel k P s ?_
  have hj : rootReflection k P s (X j) = X j - P.coroot s j • rootPoly k P s := aeval_X _ j
  have h2 : (2 : MvPolynomial (Fin n) k) * C (P.coroot s j / 2) = C (P.coroot s j) := by
    rw [← map_ofNat C 2, ← map_mul, mul_div_cancel₀ _ two_ne_zero]
  rw [two_mul_rootPoly_mul_demazure, hj, sub_sub_cancel, mul_right_comm, h2, smul_eq_C_mul]

/-- The operator vanishes exactly on the fixed polynomials. -/
theorem demazure_eq_zero_iff (p : MvPolynomial (Fin n) k) :
    demazure k P s p = 0 ↔ rootReflection k P s p = p := by
  have h := two_mul_rootPoly_mul_demazure k P s p
  constructor
  · intro h0
    rw [h0, ZeroMemClass.coe_zero, mul_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  · intro hp
    refine Subtype.ext (two_mul_rootPoly_cancel k P s ?_)
    rw [h, hp, sub_self, ZeroMemClass.coe_zero, mul_zero]

/-- The twisted Leibniz rule. -/
theorem demazure_mul (p q : MvPolynomial (Fin n) k) :
    (demazure k P s (p * q) : MvPolynomial (Fin n) k) =
      p * demazure k P s q + demazure k P s p * rootReflection k P s q := by
  refine two_mul_rootPoly_cancel k P s ?_
  have hp := two_mul_rootPoly_mul_demazure k P s p
  have hq := two_mul_rootPoly_mul_demazure k P s q
  rw [two_mul_rootPoly_mul_demazure, map_mul]
  linear_combination -p * hq - rootReflection k P s q * hp

/-- The operator is not linear over all polynomials: it kills the square of the root. -/
theorem demazure_rootPoly_mul_ne :
    (demazure k P s (rootPoly k P s * rootPoly k P s) : MvPolynomial (Fin n) k) ≠
      rootPoly k P s * demazure k P s (rootPoly k P s) := by
  have h : demazure k P s (rootPoly k P s * rootPoly k P s) = 0 := by
    rw [demazure_eq_zero_iff, map_mul, rootReflection_rootPoly, neg_mul_neg]
  rw [h, demazure_rootPoly, OneMemClass.coe_one, mul_one, ZeroMemClass.coe_zero]
  exact (rootPoly_ne_zero k P s).symm

/-- The operator lowers the degree by two. -/
theorem demazure_mem_polyPiece {a : ℤ} {p : MvPolynomial (Fin n) k} (hp : p ∈ polyPiece k n a) :
    (demazure k P s p : MvPolynomial (Fin n) k) ∈ polyPiece k n (a - 2) := by
  classical
  let _ := weightedGradedAlgebra k (fun _ : Fin n => (2 : ℤ))
  let A : ℤ → Submodule k (MvPolynomial (Fin n) k) :=
    weightedHomogeneousSubmodule k fun _ => (2 : ℤ)
  generalize hq' : (demazure k P s p : MvPolynomial (Fin n) k) = q
  have h2 : (2 * rootPoly k P s : MvPolynomial (Fin n) k) ∈ A 2 := by
    rw [two_mul]
    exact add_mem (rootPoly_mem_polyPiece k P s) (rootPoly_mem_polyPiece k P s)
  have hq : 2 * rootPoly k P s * q ∈ A a := by
    rw [← hq', two_mul_rootPoly_mul_demazure]
    exact sub_mem hp (isDegreePreserving_rootReflection k P s a p hp)
  have h0 : ∀ b, b ≠ a - 2 → (DirectSum.decompose A q b : MvPolynomial (Fin n) k) = 0 := by
    intro b hb
    refine two_mul_rootPoly_cancel k P s ?_
    rw [← DirectSum.coe_decompose_mul_add_of_left_mem A h2, mul_zero]
    exact DirectSum.decompose_of_mem_ne A hq fun h => hb (by rw [h]; ring)
  rw [← DirectSum.sum_support_decompose A q]
  refine sum_mem fun b _ => ?_
  by_cases hb : b = a - 2
  · exact hb ▸ (DirectSum.decompose A q b).2
  · rw [h0 b hb]
    exact zero_mem _

section RankTwo

open CoxeterMatrix.Realization

/-- The roots of `A₂` on `ℚ³` are the differences of neighbouring variables. -/
theorem rootPoly_rankTwo (i : Fin 2) :
    rootPoly ℚ rankTwo i = X i.castSucc - X i.succ := by
  fin_cases i <;> simp [rootPoly, rankTwo, Fin.sum_univ_three, Pi.single_apply, sub_eq_add_neg]

/-- The simple reflections of `A₂` on `ℚ³` exchange neighbouring variables. -/
theorem rootReflection_rankTwo (i : Fin 2) :
    rootReflection ℚ rankTwo i = rename (Equiv.swap i.castSucc i.succ) := by
  refine algHom_ext fun j => ?_
  rw [rename_X, rootReflection, aeval_X, rootPoly_rankTwo]
  fin_cases i <;> fin_cases j <;> simp [rankTwo, Equiv.swap_apply_def]

/-- A computed value, for the exchange of the first two of three variables. -/
theorem demazure_rankTwo :
    2 * (demazure ℚ rankTwo 0 (3 * X 0 * X 1 ^ 2 * X 2 ^ 7 + X 1 * X 2) :
        MvPolynomial (Fin 3) ℚ) = -(3 * X 0 * X 1 * X 2 ^ 7 + X 2) := by
  refine mul_left_cancel₀ (rootPoly_ne_zero ℚ rankTwo 0) ?_
  rw [← mul_assoc, mul_comm _ 2, two_mul_rootPoly_mul_demazure, rootReflection_rankTwo,
    rootPoly_rankTwo]
  simp only [map_add, map_mul, map_pow, map_ofNat, rename_X, Equiv.swap_apply_def]
  simp
  ring

/-- For `A₂` on `ℚ³` the divided difference is minus twice the Demazure operator. -/
theorem mvPolynomial_demazure_eq (i : Fin 2) (p : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.demazure ℚ i p = -2 * (demazure ℚ rankTwo i p : MvPolynomial (Fin 3) ℚ) := by
  refine Schubert.demazure_unique ℚ 2 i p _ ?_
  have h := (two_mul_rootPoly_mul_demazure ℚ rankTwo i p).trans
    (congrArg (p - ·) (DFunLike.congr_fun (rootReflection_rankTwo i) p))
  rw [rootPoly_rankTwo] at h
  refine Eq.trans ?_ h
  ring

end RankTwo

end DemazureTests

end Soergel

end Published3
