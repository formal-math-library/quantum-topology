/-
Tests for `Canon.Published2.SlTwo.ContragredientVerma`.
-/
import Canon.Lemmas.Links2.SlTwo.Irreducible
import Canon.Published2.SlTwo.ContragredientVerma

/-!
# Tests for the contragredient Verma modules of `sl(2)`

* The action on monomials (`apply_X_pow`); the constant `1` is a highest weight vector of weight
  `r`.
* For `r = n` the polynomials of degree at most `n` form the irreducible representation with the
  highest weight `n` (`apply_eq_irreducible`).
* Over a field of characteristic zero every nonzero submodule contains the highest weight vector
  (`one_mem_of_invariant`), which a reducible Verma module does not satisfy.
* Over a field of characteristic zero the module is irreducible when `r` is not a natural number
  (`eq_top_of_invariant`), and `r = 0` has the constants as a submodule.
-/

namespace Published2.SlTwo.ContragredientVermaSanity

open LieAlgebra.SpecialLinear Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {R : Type*} [CommRing R]

/-- The action on a monomial. -/
theorem apply_X_pow (r : R) (A : sl (Fin 2) R) (j : ℕ) :
    contragredientVerma r A (X ^ j) =
      C ((r - 2 * j) * A.1 0 0) * X ^ j + C (j * A.1 0 1) * X ^ (j - 1) +
        C ((r - j) * A.1 1 0) * X ^ (j + 1) := by
  have h2 : (C 2 : R[X]) = 2 := map_ofNat C 2
  cases j with
  | zero => simp [contragredientVerma]
  | succ j =>
    simp [contragredientVerma, h2]
    ring

/-- The constant `1` is killed by `e` and has weight `r`. -/
theorem apply_one (r : R) (A : sl (Fin 2) R) (hA : A.1 1 0 = 0) :
    contragredientVerma r A 1 = C (r * A.1 0 0) := by
  simpa [hA] using apply_X_pow r A 0

/-- For `r = n` the monomials of degree at most `n`, multiplied by binomial coefficients, carry the
irreducible representation with the highest weight `n`. -/
theorem apply_eq_irreducible (n : ℕ) (A : sl (Fin 2) R) (k : Fin (n + 1)) :
    contragredientVerma (n : R) A (C (n.choose k : R) * X ^ (k : ℕ)) =
      ∑ i : Fin (n + 1), C (irreducible n A i k) * (C (n.choose i : R) * X ^ (i : ℕ)) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) R := .of fun i k =>
    if i = k then (n - 2 * k) * A.1 0 0
    else if (i : ℕ) + 1 = k then k * A.1 0 1
    else if (k : ℕ) + 1 = i then (n - k) * A.1 1 0
    else 0
  have hs (m : ℕ) (c : R) (hm : n + 1 ≤ m → c = 0) :
      ∑ i : Fin (n + 1), (if (i : ℕ) = m then C c * X ^ (i : ℕ) else 0) = C c * X ^ m := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if i = m then C c * X ^ i else 0) (n + 1),
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [hm (by simpa using h), map_zero, zero_mul]
  have hi (i : Fin (n + 1)) : C (M i k) * X ^ (i : ℕ) =
      (if (i : ℕ) = k then C (((n : R) - 2 * k) * A.1 0 0) * X ^ (i : ℕ) else 0) +
        (if (i : ℕ) = k - 1 then C ((k : R) * A.1 0 1) * X ^ (i : ℕ) else 0) +
          (if (i : ℕ) = k + 1 then C (((n : R) - k) * A.1 1 0) * X ^ (i : ℕ) else 0) := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨k, hk⟩ := k
    simp only [M, Matrix.of_apply, Fin.mk.injEq]
    rcases eq_or_ne i k with rfl | h
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · simp [show i ≠ i - 1 by omega]
    · rcases eq_or_ne (i + 1) k with rfl | h1
      · simp [show i ≠ i + 1 + 1 by omega]
      · rcases eq_or_ne (k + 1) i with rfl | h2
        · simp [show k + 1 ≠ k - 1 by omega, show k + 1 + 1 ≠ k by omega]
        · rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp [h, h2, h2.symm]
          · simp [h, h1, h2, h2.symm, show i ≠ k - 1 by omega]
  have h1 : contragredientVerma (n : R) A (X ^ (k : ℕ)) =
      ∑ i : Fin (n + 1), C (M i k) * X ^ (i : ℕ) := by
    rw [apply_X_pow, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hs, hs, hs]
    · intro h
      simp [show n = k by omega]
    · intro h
      omega
    · intro h
      omega
  rw [← smul_eq_C_mul, map_smul, h1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (congrFun (binomials_mul_irreducible (A := A) (M := M) fun _ _ => rfl) i) k
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  rw [smul_eq_C_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  exact congrArg (C · * X ^ (i : ℕ)) ((mul_comm _ _).trans (h.symm.trans (mul_comm _ _)))

end

section

variable {K : Type*} [Field K] [CharZero K]

/-- The standard basis vector `e`. -/
def e : sl (Fin 2) K := ⟨!![0, 1; 0, 0], by simp [sl, Matrix.trace_fin_two]⟩

/-- The standard basis vector `f`. -/
def f : sl (Fin 2) K := ⟨!![0, 0; 1, 0], by simp [sl, Matrix.trace_fin_two]⟩

/-- Over a field of characteristic zero a nonzero submodule contains the highest weight vector. -/
theorem one_mem_of_invariant (r : K) (W : Submodule K K[X])
    (hW : ∀ A, ∀ p ∈ W, contragredientVerma r A p ∈ W) (h0 : W ≠ ⊥) : 1 ∈ W := by
  have key (n : ℕ) : ∀ p ∈ W, p ≠ 0 → p.natDegree = n → (1 : K[X]) ∈ W := by
    induction n with
    | zero =>
      intro p hp hp0 hn
      rw [eq_C_of_natDegree_eq_zero hn] at hp hp0
      have h := W.smul_mem (p.coeff 0)⁻¹ hp
      rwa [smul_C, smul_eq_mul, inv_mul_cancel₀ (fun h => hp0 (by rw [h, map_zero])), C_1] at h
    | succ n ih =>
      intro p hp hp0 hn
      have hd : derivative p ∈ W := by simpa [contragredientVerma, e] using hW e p hp
      refine ih _ hd (fun h => ?_) (by rw [natDegree_derivative, hn, Nat.add_sub_cancel])
      rw [derivative_eq_zero.1 h] at hn
      omega
  obtain ⟨p, hp, hp0⟩ := W.exists_mem_ne_zero_of_ne_bot h0
  exact key _ p hp hp0 rfl

/-- Over a field of characteristic zero the module is irreducible when `r` is not a natural
number. -/
theorem eq_top_of_invariant (r : K) (hr : ∀ n : ℕ, r ≠ n) (W : Submodule K K[X])
    (hW : ∀ A, ∀ p ∈ W, contragredientVerma r A p ∈ W) (h0 : W ≠ ⊥) : W = ⊤ := by
  have hX (j : ℕ) : (X ^ j : K[X]) ∈ W := by
    induction j with
    | zero => simpa using one_mem_of_invariant r W hW h0
    | succ j ih =>
      have h := W.smul_mem (r - j)⁻¹ (hW f _ ih)
      rw [apply_X_pow] at h
      simpa [f, ← map_sub, ← map_natCast C, smul_eq_C_mul, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (sub_ne_zero.2 (hr j))] using h
  refine eq_top_iff.2 fun p _ => ?_
  rw [p.as_sum_range_C_mul_X_pow]
  exact W.sum_mem fun i _ => by simpa [smul_eq_C_mul] using W.smul_mem (p.coeff i) (hX i)

end

end Published2.SlTwo.ContragredientVermaSanity
