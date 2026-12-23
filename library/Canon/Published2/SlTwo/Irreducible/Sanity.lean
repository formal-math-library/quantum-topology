/-
Tests for `Canon.Published2.SlTwo.Irreducible`.
-/
import Canon.Lemmas.Links2.SlTwo.Irreducible
import Canon.Published2.SlTwo.Irreducible
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for the irreducible representations of `sl(2)`

* The action of `h`, `e` and `f` on the basis vectors.
* `A` acts on the monomials, multiplied by binomial coefficients, as the derivation that is `A` on
  the two variables (`derivation_monomial`).
* For `n = 1` it is the standard representation.
* Over a field of characteristic zero the only invariant subspaces are `0` and the whole space.
* The matrices for `n = 2`.
-/

namespace Published2.SlTwo.Sanity

open LieAlgebra.SpecialLinear Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-- The element of `sl(2)` with the rows `a, b` and `c, -a`. -/
def elt (a b c : R) : sl (Fin 2) R := ⟨!![a, b; c, -a], by simp [sl, Matrix.trace_fin_two]⟩

/-- `h vₖ = (n - 2 k) vₖ`. -/
theorem irreducible_h (n : ℕ) (k : Fin (n + 1)) :
    irreducible n (elt (1 : R) 0 0) *ᵥ Pi.single k 1 =
      (n - 2 * k : R) • (Pi.single k 1 : Fin (n + 1) → R) := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply]
  simp only [irreducible_apply, elt]
  split_ifs <;> simp

/-- `e vₖ₊₁ = (n - k) vₖ`. -/
theorem irreducible_e (n k : ℕ) (hk : k + 1 < n + 1) :
    irreducible n (elt (0 : R) 1 0) *ᵥ Pi.single ⟨k + 1, hk⟩ 1 =
      (n - k : R) • (Pi.single ⟨k, by omega⟩ 1 : Fin (n + 1) → R) := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply]
  simp only [irreducible_apply, elt, Fin.ext_iff]
  split_ifs <;> first | omega | simp

/-- `f vₖ = (k + 1) vₖ₊₁`. -/
theorem irreducible_f (n k : ℕ) (hk : k + 1 < n + 1) :
    irreducible n (elt (0 : R) 0 1) *ᵥ Pi.single ⟨k, by omega⟩ 1 =
      (k + 1 : R) • (Pi.single ⟨k + 1, hk⟩ 1 : Fin (n + 1) → R) := by
  ext i
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, Pi.single_apply]
  simp only [irreducible_apply, elt, Fin.ext_iff]
  split_ifs <;> first | omega | simp

/-- The matrix of the derivation that is `A` on the two variables, in the basis of monomials. -/
def monomialMatrix (n : ℕ) (A : sl (Fin 2) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i k =>
    if i = k then (n - 2 * k) * A.1 0 0
    else if (i : ℕ) + 1 = k then k * A.1 0 1
    else if (k : ℕ) + 1 = i then (n - k) * A.1 1 0
    else 0

/-- Its column `k`, as a combination of any elements. -/
theorem sum_monomialMatrix_smul {M : Type*} [AddCommGroup M] [Module R M] (n : ℕ)
    (A : sl (Fin 2) R) (k : Fin (n + 1)) (P : ℕ → M) :
    ∑ i : Fin (n + 1), monomialMatrix n A i k • P i =
      ((n - 2 * k : R) * A.1 0 0) • P k + (k * A.1 0 1 : R) • P (k - 1) +
        ((n - k : R) * A.1 1 0) • P (k + 1) := by
  have h : ∀ i : Fin (n + 1), monomialMatrix n A i k • P i =
      (if (k : ℕ) = i then ((n - 2 * k : R) * A.1 0 0) • P i else 0) +
      (if (k : ℕ) + 1 = i then ((n - k : R) * A.1 1 0) • P i else 0) +
      (if (i : ℕ) + 1 = k then (k * A.1 0 1 : R) • P i else 0) := fun i => by
    simp only [monomialMatrix, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  simp only [h, Finset.sum_add_distrib]
  rw [sum_ite_val (k : ℕ) fun i => ((n - 2 * k : R) * A.1 0 0) • P i,
    sum_ite_val ((k : ℕ) + 1) fun i => ((n - k : R) * A.1 1 0) • P i, if_pos k.2]
  have h1 : (if (k : ℕ) + 1 < n + 1 then ((n - k : R) * A.1 1 0) • P (k + 1) else 0) =
      ((n - k : R) * A.1 1 0) • P (k + 1) := by
    split_ifs with hk
    · rfl
    · simp [show n = k by omega]
  have h2 : ∑ i : Fin (n + 1), (if (i : ℕ) + 1 = k then (k * A.1 0 1 : R) • P i else 0) =
      (k * A.1 0 1 : R) • P (k - 1) := by
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero => simp
    | succ k =>
      have hk' : ∀ i : Fin (n + 1), ((i : ℕ) + 1 = k + 1) = (k = i) := fun i => by
        simp [eq_comm]
      simp only [hk']
      rw [sum_ite_val k fun i => (((k + 1 : ℕ) : R) * A.1 0 1) • P i, if_pos (by omega)]
      simp
  rw [h1, h2]
  abel

open MvPolynomial in
/-- The derivation of the polynomials in `X` and `Y` that is `A` on the two variables, on a
monomial. -/
theorem derivation_eq_sum (n : ℕ) (A : sl (Fin 2) R) (k : Fin (n + 1)) :
    mkDerivation R (fun l : Fin 2 => ∑ m, A.1 m l • (X m : MvPolynomial (Fin 2) R))
        (X 0 ^ (n - k : ℕ) * X 1 ^ (k : ℕ)) =
      ∑ i : Fin (n + 1), monomialMatrix n A i k • (X 0 ^ (n - i : ℕ) * X 1 ^ (i : ℕ)) := by
  rw [sum_monomialMatrix_smul n A k fun i =>
    (X 0 ^ (n - i : ℕ) * X 1 ^ i : MvPolynomial (Fin 2) R)]
  have hC : A.1 1 1 = -A.1 0 0 := by
    have hC : Matrix.trace A.1 = 0 := A.2
    rw [Matrix.trace_fin_two] at hC
    exact eq_neg_of_add_eq_zero_right hC
  have h2 : (C 2 : MvPolynomial (Fin 2) R) = 2 := map_ofNat C 2
  obtain ⟨k, hk⟩ := k
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hk)
  have e1 : k + m - k = m := by omega
  rcases k with _ | k <;> rcases m with _ | m
  · simp
  · simp [Derivation.leibniz_pow, mkDerivation_X, Fin.sum_univ_two, smul_eq_C_mul]
    ring
  · simp [Derivation.leibniz_pow, mkDerivation_X, Fin.sum_univ_two, hC, h2, smul_eq_C_mul]
    ring
  · have e3 : k + 1 + (m + 1) - k = m + 2 := by omega
    have e4 : k + 1 + (m + 1) - (k + 1 + 1) = m := by omega
    simp [Derivation.leibniz_pow, mkDerivation_X, Fin.sum_univ_two, hC, h2, smul_eq_C_mul,
      e3, e4]
    ring

open MvPolynomial in
/-- The derivation is given by the matrix of `A` on the monomials multiplied by binomial
coefficients. -/
theorem derivation_monomial (n : ℕ) (A : sl (Fin 2) R) (k : Fin (n + 1)) :
    mkDerivation R (fun l : Fin 2 => ∑ m, A.1 m l • (X m : MvPolynomial (Fin 2) R))
        ((n.choose k : R) • (X 0 ^ (n - k : ℕ) * X 1 ^ (k : ℕ))) =
      ∑ i : Fin (n + 1), irreducible n A i k •
        (n.choose i : R) • (X 0 ^ (n - i : ℕ) * X 1 ^ (i : ℕ)) := by
  rw [Derivation.map_smul, derivation_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (binomials_mul_irreducible (A := A) (M := monomialMatrix n A)
    fun _ _ => rfl) i) k
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  rw [smul_smul, smul_smul, mul_comm, ← h, mul_comm]

/-- For `n = 1` the representation is the standard one. -/
theorem irreducible_one (A : sl (Fin 2) R) : irreducible 1 A = A.1 := by
  have hC : Matrix.trace A.1 = 0 := A.2
  rw [Matrix.trace_fin_two] at hC
  have := eq_neg_of_add_eq_zero_right hC
  ext i j
  fin_cases i <;> fin_cases j <;> simp [irreducible_apply, this]
  all_goals ring

/-- The matrices for `n = 2`. -/
theorem irreducible_two (a b c : R) :
    irreducible 2 (elt a b c) = !![2 * a, 2 * b, 0; c, 0, b; 0, 2 * c, -2 * a] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [irreducible_apply, elt]
  all_goals ring

/-- Over a field of characteristic zero the representation is irreducible: a subspace that is
mapped to itself by all matrices is zero or the whole space. -/
theorem eq_bot_or_eq_top {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (W : Submodule K (Fin (n + 1) → K))
    (hW : ∀ A, ∀ w ∈ W, irreducible n A *ᵥ w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.1 hne
  have hE : ∀ (w : Fin (n + 1) → K) (i : Fin (n + 1)), (irreducible n (elt 0 1 0) *ᵥ w) i =
      if h : (i : ℕ) + 1 < n + 1 then ((n : K) - i) * w ⟨i + 1, h⟩ else 0 := fun w i => by
    rw [Matrix.mulVec, dotProduct]
    have h0 : ∀ j : Fin (n + 1), (i : ℕ) + 1 ≠ j → irreducible n (elt (0 : K) 1 0) i j * w j = 0 :=
      fun j hj => by simp [irreducible_apply, elt, hj]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i + 1, h⟩]
      · simp [irreducible_apply, elt, Fin.ext_iff]
      · exact fun j _ hj => h0 j fun e => hj (Fin.ext e.symm)
      · simp
    · exact Finset.sum_eq_zero fun j _ => h0 j fun e => h (e ▸ j.2)
  have htop : ∀ (k : ℕ) (hk : k < n + 1) (w : Fin (n + 1) → K), w ∈ W →
      (∀ j : Fin (n + 1), k < j → w j = 0) → w ⟨k, hk⟩ ≠ 0 →
        (Pi.single ⟨0, by omega⟩ 1 : Fin (n + 1) → K) ∈ W := by
    intro k
    induction k with
    | zero =>
      intro hk w hw h0 hne
      have : w = w ⟨0, hk⟩ • (Pi.single ⟨0, hk⟩ 1 : Fin (n + 1) → K) := by
        ext j
        rcases Nat.eq_zero_or_pos (j : ℕ) with h | h
        · obtain rfl : j = ⟨0, hk⟩ := Fin.ext h
          simp
        · have : j ≠ ⟨0, hk⟩ := fun e => by simp [e] at h
          rw [Pi.smul_apply, Pi.single_eq_of_ne this, smul_zero, h0 j h]
      rw [this] at hw
      exact (W.smul_mem_iff hne).1 hw
    | succ k ih =>
      intro hk w hw h0 hne
      refine ih (by omega) _ (hW (elt 0 1 0) w hw) (fun j hj => ?_) ?_
      · rw [hE]
        split_ifs with h
        · rw [h0 _ (by simpa using hj), mul_zero]
        · rfl
      · rw [hE, dif_pos hk]
        exact mul_ne_zero
          (sub_ne_zero.2 (Nat.cast_injective.ne (Nat.lt_of_succ_lt_succ hk).ne')) hne
  classical
  obtain ⟨k, hk, hmax⟩ : ∃ k : Fin (n + 1), w k ≠ 0 ∧ ∀ j, k < j → w j = 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
    obtain ⟨k, hk, hmax⟩ := (Finset.univ.filter fun j => w j ≠ 0).exists_max_image id
      ⟨i, by simpa using hi⟩
    refine ⟨k, by simpa using hk, fun j hj => by_contra fun h => ?_⟩
    exact absurd (hmax j (by simpa using h)) (not_le.2 hj)
  have h0 := htop k k.2 w hw hmax hk
  have hall : ∀ (i : ℕ) (hi : i < n + 1), (Pi.single ⟨i, hi⟩ 1 : Fin (n + 1) → K) ∈ W := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      have := hW (elt 0 0 1) _ (ih (by omega))
      rw [irreducible_f n i hi] at this
      exact (W.smul_mem_iff (Nat.cast_add_one_ne_zero i)).1 this
  rw [eq_top_iff, ← (Pi.basisFun K (Fin (n + 1))).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  simpa using hall i i.2

end Published2.SlTwo.Sanity
