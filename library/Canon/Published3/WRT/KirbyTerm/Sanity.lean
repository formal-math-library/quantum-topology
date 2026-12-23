/-
Tests for the terms of the sum in the surgery formula of Reshetikhin and Turaev.
-/
import Canon.Published3.WRT.KirbyTerm
import Canon.Lemmas.LinkPoly.ChebyshevFraming
import Canon.Lemmas.Links3.WRT.ColouringSum
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.WRT.BracketTools
import Canon.Published3.WRT.KirbyBracket
import Canon.WRT.Bracket

/-!
# Tests for the terms of the Kirby sum

The term is `0` if a dimension is `0`, and `1` if all dimensions are `1`. It is `∏ [n_c]²` on a
diagram without crossings, `(-1)^{n-1} a^{n²-1} [n]²` on the circle with a positive curl, and
`[n] [2] [2n]` on the Hopf link. The sum of the terms is the sum in the surgery formula of the
library and the coloured Jones polynomial with the colour `∑ₙ [n] Vₙ`.
-/

namespace Published3.KirbyTermSanity

open Polynomial Diagram QuantumGroup Published3.WRT
open scoped LaurentPolynomial
open LaurentPolynomial (T T_pow)

variable {R : Type*} [CommRing R] (a : Rˣ) (D : PD)

/-- The quantum integer `[i + 1]` at `a²` is, up to the sign `(-1)^i`, the value of the Chebyshev
polynomial `S_i` at the bracket `-a² - a⁻²` of a circle. -/
theorem eval_chebyshevS : ∀ i : ℕ, (Chebyshev.S R i).eval (-(a : R) ^ 2 - ((a⁻¹ : Rˣ) : R) ^ 2) =
    (-1) ^ i * qInt (a ^ 2) ((i : ℤ) + 1)
  | 0 => by simp
  | 1 => by
    have h := qInt_two (a ^ 2)
    simp only [Nat.cast_one, one_add_one_eq_two, h, Chebyshev.S_one, eval_X]
    simp
    ring
  | i + 2 => by
    have h1 := eval_chebyshevS i
    have h2 := eval_chebyshevS (i + 1)
    have h3 := qInt_two_mul (a ^ 2) ((i : ℤ) + 1 + 1)
    have h4 : qInt (a ^ 2) 2 = (a : R) ^ 2 + ((a⁻¹ : Rˣ) : R) ^ 2 := by rw [qInt_two]; simp
    rw [add_sub_cancel_right, h4] at h3
    push_cast at h1 h2 ⊢
    rw [Chebyshev.S_add_two, eval_sub, eval_mul, eval_X, h1, h2,
      show (i : ℤ) + 2 + 1 = i + 1 + 1 + 1 by ring]
    linear_combination (-1) ^ i * h3

/-- The term is `0` if some dimension is `0`. -/
theorem kirbyTerm_eq_zero {n : D.Component → ℕ} {c : D.Component} (hc : n c = 0) :
    kirbyTerm a D n = 0 := by
  rw [kirbyTerm, Finset.prod_eq_zero (Finset.mem_univ c) (by rw [hc]; exact qInt_zero _), zero_mul]

/-- The term is `1` if all dimensions are `1`. -/
theorem kirbyTerm_one : kirbyTerm a D (fun _ => 1) = 1 := by
  simp only [kirbyTerm, Nat.cast_one, qInt_one, Finset.prod_const_one, one_mul, tsub_self, pow_zero,
    sub_self, Chebyshev.S_zero]
  exact LinkPoly.sum_piFinset_prod_coeff_mul_bracketAt_cable_one _ D

/-- The signs of the colours can be taken out. -/
theorem kirbyTerm_eq (n : D.Component → ℕ) :
    kirbyTerm a D n = (∏ c, (-1) ^ (n c - 1) * qInt (a ^ 2) (n c)) *
      LinkPoly.multiBracketAt a D fun c => Chebyshev.S R ((n c : ℤ) - 1) := by
  have h := LinkPoly.multiBracketAt_C_mul a D (fun c => (-1) ^ (n c - 1))
    fun c => Chebyshev.S R ((n c : ℤ) - 1)
  simp only [C_pow, C_neg, C_1] at h
  rw [kirbyTerm, h, Finset.prod_mul_distrib]
  ring

/-- On a diagram without crossings, which draws an unlink with framings `0`, the term is
`∏_c [n_c]²`. -/
theorem kirbyTerm_of_numCrossings_eq_zero (hD : D.numCrossings = 0) (n : D.Component → ℕ) :
    kirbyTerm a D n = ∏ c, qInt (a ^ 2) (n c) ^ 2 := by
  rw [kirbyTerm_eq, LinkPoly.multiBracketAt_of_numCrossings_eq_zero _ _ hD,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  obtain h | ⟨i, h⟩ : n c = 0 ∨ ∃ i, n c = i + 1 := by
    rcases n c with _ | i
    · exact Or.inl rfl
    · exact Or.inr ⟨i, rfl⟩
  · simp [h]
  · rw [h, add_tsub_cancel_right, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      eval_chebyshevS]
    have hs : (-1 : R) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    linear_combination qInt (a ^ 2) ((i : ℤ) + 1) ^ 2 * hs

/-- The value at `a` of the Laurent polynomial `T ^ 2n + T ^ (2n - 4) + ⋯ + T ^ (-2n)` is the
quantum integer `[n + 1]` at `a²`. -/
theorem eval₂_sum_T (n : ℕ) :
    LaurentPolynomial.eval₂ (Int.castRingHom R) a
      (∑ j ∈ Finset.range (n + 1), T (2 * (n : ℤ) - 4 * j)) = qInt (a ^ 2) ((n : ℤ) + 1) := by
  have h := qInt_natCast (a ^ 2) (n + 1)
  push_cast at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LaurentPolynomial.eval₂_T, ← zpow_natCast, ← zpow_mul]
  congr 2
  push_cast
  ring

/-- The circle with one positive curl has the term `(-1)^{n-1} a^{n²-1} [n]²`, for `n = i + 1`: the
curl acts on the colour by `(-1)^i a^{i² + 2i}`. -/
theorem kirbyTerm_kink (i : ℕ) :
    kirbyTerm a (Example.kinkCode true) (fun _ => i + 1) =
      (-1) ^ i * (a : R) ^ (i ^ 2 + 2 * i) * qInt (a ^ 2) ((i : ℤ) + 1) ^ 2 := by
  have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom R) a)
    (LinkPoly.multiBracket_kinkCode_chebyshevS_eq true i)
  rw [LinkPoly.eval₂_multiBracket, map_mul, map_mul, map_mul, eval₂_sum_T] at h
  simp only [Chebyshev.map_S, if_true, map_pow, map_neg, map_one, LaurentPolynomial.eval₂_T] at h
  rw [kirbyTerm_eq, Finset.prod_const, Finset.card_univ, PD.card_component_kinkCode, pow_one]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, add_tsub_cancel_right]
  rw [h]
  have hs : (-1 : R) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  have ha : ((a ^ ((i : ℤ) ^ 2 + 2 * i) : Rˣ) : R) = (a : R) ^ (i ^ 2 + 2 * i) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast]
    push_cast
    rfl
  rw [ha]
  linear_combination (-1) ^ i * (a : R) ^ (i ^ 2 + 2 * i) * qInt (a ^ 2) ((i : ℤ) + 1) ^ 2 * hs

/-- On the Hopf link with the dimensions `i + 1` and `2` the term is `[i + 1] [2] [2 (i + 1)]`. -/
theorem kirbyTerm_hopf (i : ℕ) :
    kirbyTerm a Example.hopfCode (fun c =>
        if c = Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then i + 1 else 2) =
      qInt (a ^ 2) ((i : ℤ) + 1) * qInt (a ^ 2) 2 * qInt (a ^ 2) (2 * ((i : ℤ) + 1)) := by
  have h := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom R) a)
    (LinkPoly.multiBracket_hopfCode_chebyshevS_X i)
  have h1 := eval₂_sum_T a (2 * i + 1)
  push_cast at h1
  rw [LinkPoly.eval₂_multiBracket, map_mul, h1, map_pow, map_neg, map_one] at h
  have h2 : ∀ c : Example.hopfCode.Component, Chebyshev.S R (((if c =
      Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then i + 1 else 2 : ℕ) : ℤ) - 1) =
      (if c = Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4)) then
        Chebyshev.S ℤ[T;T⁻¹] (i : ℤ) else X).map
          (LaurentPolynomial.eval₂ (Int.castRingHom R) a) := by
    intro c
    split_ifs
    · simp
    · simp
  have h3 : Fintype.card Example.hopfCode.Component = 2 := by decide
  rw [kirbyTerm_eq]
  simp only [h2, h]
  rw [Fintype.prod_eq_mul_prod_compl (Example.hopfCode.componentOf ((0 : Fin 2), (0 : ZMod 4))),
    if_pos rfl, Finset.prod_congr rfl fun c hc => by
      rw [if_neg (by simpa using hc)], Finset.prod_const, Finset.card_compl, h3,
    Finset.card_singleton]
  have hs : (-1 : R) ^ i * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [show 2 * ((i : ℤ) + 1) = 2 * i + 1 + 1 by ring, pow_succ (-1 : R) i]
  linear_combination
    qInt (a ^ 2) ((i : ℤ) + 1) * qInt (a ^ 2) 2 * qInt (a ^ 2) (2 * i + 1 + 1) * hs

/-- The sum of the terms over the dimensions `1, …, r - 1` is the sum in the surgery formula of the
library, for the diagram with the writhes of its components as framings. -/
theorem sum_kirbyTerm (o : D.Orientation) (r : ℕ) :
    ∑ i ∈ Fintype.piFinset fun _ : D.Component => Finset.range (r - 1),
        kirbyTerm a D (fun c => i c + 1) =
      _root_.WRT.colouredSum a (Finset.range (r - 1)) D o fun c => D.linking o c c := by
  simp only [_root_.WRT.colouredSum, _root_.WRT.twistedColor, sub_self, zpow_zero, Units.val_one,
    mul_one]
  rw [multiBracketAt_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kirbyTerm_eq]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, add_tsub_cancel_right,
    ← eval_chebyshevS]
  simp

/-- The sum of the terms over the dimensions `1, …, r - 1`, at `A = -q^{1/4}`, is the coloured Jones
polynomial with the colour `∑ₙ [n] Vₙ` on every component. -/
theorem sum_kirbyTerm_neg_laurentVariable (r : ℕ) :
    ∑ i ∈ Fintype.piFinset fun _ : D.Component => Finset.range (r - 1),
        kirbyTerm (-_root_.WRT.laurentVariable) D (fun c => i c + 1) = kirbyJones r D := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kirbyTerm]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, add_tsub_cancel_right]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  have h := eval₂_sum_T (-_root_.WRT.laurentVariable) (i c)
  rw [← h, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 2 * (i c : ℤ) - 4 * j = 2 * (i c - 2 * j) by ring, LaurentPolynomial.eval₂_T, zpow_mul,
    Even.neg_zpow (by decide), ← zpow_mul, show _root_.WRT.laurentVariable =
      (LaurentPolynomial.isUnit_T 1).unit from Units.ext rfl, LaurentPolynomial.val_unit_T_zpow]

end Published3.KirbyTermSanity
