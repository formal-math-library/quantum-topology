/-
Tests for the couplings of the fermionic formula and the Q-system.
-/
import Canon.Published2.Fermionic
import Canon.RootSystem.FermionicSum
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the fermionic formula and the Q-system

The coupling is compared with the vacancy numbers of the library.  The last term of the Q-system is
written out for the matrices of type `B₂` and `G₂`.  The normalised characters of the symmetric
powers solve the Q-system of `sl₃`, and in every convergent solution the first coefficients are
those of Kirillov–Reshetikhin modules.
-/

namespace Published2.FermionicTests

open Fermionic QuantumGroup Finset MvPolynomial

section Coupling

variable {I : Type*} [DecidableEq I]

/-- The coupling is symmetric. -/
theorem isSymm_coupling (A : Matrix I I ℤ) : (coupling A).IsSymm := by
  ext p q
  by_cases h : p.1 = q.1
  · simp [coupling, h, min_comm]
  · simp [coupling, h, Ne.symm h, max_comm]

/-- The coupling in terms of the symmetrizers. -/
theorem coupling_eq (C : CartanDatum I) (i j : I) (k l : ℕ) :
    (coupling C.cartan (i, k) (j, l) : ℚ) =
      -((C.d i : ℚ) * C.cartan i j * min ((k : ℚ) / C.d j) ((l : ℚ) / C.d i)) := by
  have hi : (0 : ℚ) < C.d i := by exact_mod_cast C.d_pos i
  have hj : (0 : ℚ) < C.d j := by exact_mod_cast C.d_pos j
  by_cases h : i = j
  · subst h
    rw [min_div_div_right hi.le, C.cartan_diag]
    simp only [coupling, Matrix.of_apply, if_true]
    push_cast
    field_simp
  · have hs : (C.d i : ℚ) * C.cartan i j = C.d j * C.cartan j i := by exact_mod_cast C.symm i j
    have hc : (0 : ℚ) ≤ -((C.d i : ℚ) * C.cartan i j) := by
      have : (C.cartan i j : ℚ) ≤ 0 := by exact_mod_cast C.cartan_nonpos i j h
      nlinarith
    rw [← neg_mul, mul_min_of_nonneg _ _ hc]
    simp only [coupling, Matrix.of_apply, if_neg h]
    push_cast
    congr 1
    · rw [hs]
      field_simp
    · field_simp

/-- The coupling gives the part of the vacancy numbers that depends on `N`. -/
theorem vacancy_eq [Fintype I] (C : CartanDatum I) (ν N : (I × ℕ+) →₀ ℕ) (i : I) (k : ℕ+) :
    C.vacancy ν N i k = C.vacancy ν 0 i k +
      N.sum fun p n => (n : ℚ) * coupling C.cartan (i, k) (p.1, p.2) := by
  simp only [CartanDatum.vacancy, coupling_eq, Finsupp.sum_zero_index, sub_zero]
  rw [sub_eq_add_neg, Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

end Coupling

section NeighborTerm

variable {M : Type*} [CommMonoid M]

/-- The last term for the type `B₂`: at the long root one factor with the double index, at the short
root two factors with half the index. -/
theorem neighborTerm_B (Q : Fin 2 → ℕ → M) (r : ℕ) :
    neighborTerm !![2, -1; -2, 2] Q 0 r = Q 1 (2 * r) ∧
      neighborTerm !![2, -1; -2, 2] Q 1 (2 * r) = Q 0 r * Q 0 r ∧
        neighborTerm !![2, -1; -2, 2] Q 1 (2 * r + 1) = Q 0 r * Q 0 (r + 1) := by
  have h0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [neighborTerm, h0, h1, prod_range_succ, show (2 * r + 1) / 2 = r by omega,
    show (2 * r + 1 + 1) / 2 = r + 1 by omega]

/-- The last term for the type `G₂` at the short root. -/
theorem neighborTerm_G (Q : Fin 2 → ℕ → M) (r : ℕ) :
    neighborTerm !![2, -1; -3, 2] Q 1 (3 * r) = Q 0 r * Q 0 r * Q 0 r ∧
      neighborTerm !![2, -1; -3, 2] Q 1 (3 * r + 1) = Q 0 r * Q 0 r * Q 0 (r + 1) ∧
        neighborTerm !![2, -1; -3, 2] Q 1 (3 * r + 2) = Q 0 r * Q 0 (r + 1) * Q 0 (r + 1) := by
  have h1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [neighborTerm, h1, prod_range_succ, show (3 * r + 1) / 3 = r by omega,
    show (3 * r + 2) / 3 = r by omega, 
    show (3 * r + 1 + 2) / 3 = r + 1 by omega, 
    show (3 * r + 2 + 2) / 3 = r + 1 by omega]

end NeighborTerm

section QSystem

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] {A : Matrix I I ℤ}
  {Q : I → ℕ → MvPolynomial I R}

/-- The coefficient of a variable in a product. -/
theorem coeff_single_mul {I : Type*} [DecidableEq I] (p q : MvPolynomial I R) (j : I) :
    (p * q).coeff (Finsupp.single j 1) =
      p.constantCoeff * q.coeff (Finsupp.single j 1) +
        p.coeff (Finsupp.single j 1) * q.constantCoeff := by
  rw [coeff_mul, Finsupp.antidiagonal_single, sum_map]
  simp [Finset.antidiagonal, Multiset.Nat.antidiagonal_succ, constantCoeff_eq]

/-- In a convergent solution the polynomial `Q_k^(i)`, for `k ≥ 1`, begins with `1 + y_i`, as the
normalised character of a Kirillov–Reshetikhin module does. -/
theorem coeff_single (h : IsConvergentSolution A Q) (i j : I) (k : ℕ) :
    (Q i (k + 1)).coeff (Finsupp.single j 1) = if i = j then 1 else 0 := by
  set x : ℕ → R := fun k => (Q i k).coeff (Finsupp.single j 1) with hx
  have hN : (neighborTerm A Q i 1).constantCoeff = 1 := by
    simp [neighborTerm, map_prod, h.constantCoeff]
  have hx0 : x 0 = 0 := by
    simp [hx, h.zero, coeff_one, Finsupp.single_eq_zero, eq_comm (a := (0 : I →₀ ℕ))]
  have hstep : ∀ k, 2 * x (k + 1) = x (k + 2) + x k + if k = 0 ∧ i = j then 1 else 0 := fun k => by
    have e := congrArg (coeff (Finsupp.single j 1)) (h.sq i k)
    rw [sq, coeff_add, coeff_single_mul, coeff_single_mul, coeff_single_mul] at e
    simp only [h.constantCoeff, one_mul, mul_one] at e
    rcases k with _ | k
    · have hX : (X i : MvPolynomial I R).coeff (Finsupp.single j 1) = if i = j then 1 else 0 := by
        rw [coeff_X]
        simp [Finsupp.single_left_inj]
      rw [zero_add, pow_one, hN, hX, constantCoeff_X, zero_mul, zero_add, mul_one] at e
      simp only [true_and]
      linear_combination e
    · have hX : (X i ^ (k + 1 + 1) : MvPolynomial I R).coeff (Finsupp.single j 1) = 0 := by
        refine (coeff_X_pow _ _ _).trans (if_neg fun h => ?_)
        have := DFunLike.congr_fun h i
        rw [Finsupp.single_eq_same, Finsupp.single_apply] at this
        split_ifs at this
        all_goals omega
      rw [map_pow, constantCoeff_X, hX, zero_pow (by omega), zero_mul, zero_mul, add_zero,
        add_zero] at e
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, if_false]
      linear_combination e
  have hd : ∀ k, x (k + 2) - x (k + 1) = x 1 - x 0 - if i = j then 1 else 0 := fun k => by
    induction k with
    | zero =>
      have := hstep 0
      simp only [true_and] at this
      linear_combination -this
    | succ k ih =>
      have := hstep (k + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, if_false] at this
      linear_combination ih - this
  obtain ⟨c, hc⟩ := h.limit i (Finsupp.single j 1)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hc
  have h1 : x 1 = if i = j then 1 else 0 := by
    have e : x (n + 2) - x (n + 1) = 0 :=
      sub_eq_zero.2 ((hn (n + 2) (by omega)).trans (hn (n + 1) (by omega)).symm)
    have := (hd n).symm.trans e
    rw [hx0] at this
    linear_combination this
  have hk : ∀ k, x (k + 1) = x 1 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      have := hd k
      rw [hx0, h1] at this
      linear_combination this + ih + 0 * h1
  exact (hk k).trans h1

/-- The identity behind the Q-system of `sl₃`, for the complete symmetric polynomials in `1`, `u`
and `u * v`. -/
theorem sq_sum_pow {S : Type*} [CommRing S] [IsDomain S] {u v : S} (hu : u ≠ 1) (hv : v ≠ 1)
    (huv : u * v ≠ 1) (k : ℕ) :
    (∑ a ∈ range (k + 2), u ^ a * ∑ b ∈ range (a + 1), v ^ b) ^ 2 =
      (∑ a ∈ range (k + 3), u ^ a * ∑ b ∈ range (a + 1), v ^ b) *
          (∑ a ∈ range (k + 1), u ^ a * ∑ b ∈ range (a + 1), v ^ b) +
        u ^ (k + 1) * ∑ a ∈ range (k + 2), v ^ a * ∑ b ∈ range (a + 1), u ^ b := by
  have key : ∀ (u v : S) (k : ℕ), (u - 1) * (v - 1) * (u * v - 1) *
      ∑ a ∈ range (k + 1), u ^ a * ∑ b ∈ range (a + 1), v ^ b =
        v * ((u * v) ^ (k + 1) - 1) * (u - 1) - (u ^ (k + 1) - 1) * (u * v - 1) := fun u v k => by
    induction k with
    | zero => simp; ring
    | succ k ih =>
      have hg := mul_geom_sum v (k + 2)
      rw [sum_range_succ, mul_add, ih]
      linear_combination (u - 1) * (u * v - 1) * u ^ (k + 1) * hg
  have hne : (u - 1) * (v - 1) * (u * v - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hu) (sub_ne_zero.2 hv)) (sub_ne_zero.2 huv)
  refine mul_left_cancel₀ (pow_ne_zero 2 hne) ?_
  have h0 := key u v k
  have h1 := key u v (k + 1)
  have h2 := key u v (k + 2)
  have h3 := key v u (k + 1)
  set a := ∑ a ∈ range (k + 1), u ^ a * ∑ b ∈ range (a + 1), v ^ b
  set b := ∑ a ∈ range (k + 2), u ^ a * ∑ b ∈ range (a + 1), v ^ b
  set c := ∑ a ∈ range (k + 3), u ^ a * ∑ b ∈ range (a + 1), v ^ b
  set d := ∑ a ∈ range (k + 2), v ^ a * ∑ b ∈ range (a + 1), u ^ b
  set D := (u - 1) * (v - 1) * (u * v - 1)
  calc D ^ 2 * b ^ 2 = (D * b) ^ 2 := by ring
    _ = (D * c) * (D * a) + D * u ^ (k + 1) * ((v - 1) * (u - 1) * (v * u - 1) * d) := by
      rw [h0, h1, h2, h3]
      ring
    _ = _ := by ring

/-- The normalised characters of the symmetric powers of the vector representation of `sl₃` and of
its dual solve the Q-system. -/
theorem isConvergentSolution_sl_three :
    IsConvergentSolution (R := ℤ) !![2, -1; -1, 2] fun i k =>
      ∑ a ∈ range (k + 1), X i ^ a * ∑ b ∈ range (a + 1), X (i + 1) ^ b := by
  refine ⟨fun i => by simp, fun i k => ?_, fun i k => ?_, fun i m => ?_⟩
  · rw [map_sum, sum_range_succ']
    simp
  · have hX : ∀ j : Fin 2, (X j : MvPolynomial (Fin 2) ℤ) ≠ 1 := fun j h => by
      simpa using congrArg constantCoeff h
    have hXX : (X i * X (i + 1) : MvPolynomial (Fin 2) ℤ) ≠ 1 := fun h => by
      simpa using congrArg constantCoeff h
    rw [sq_sum_pow (hX i) (hX (i + 1)) hXX k]
    congr 2
    fin_cases i
    · simp [neighborTerm, show (univ : Finset (Fin 2)).erase 0 = {1} by decide]
    · simp [neighborTerm, show (univ : Finset (Fin 2)).erase 1 = {0} by decide]
  · refine ⟨(∑ a ∈ range (m i + 1), X i ^ a * ∑ b ∈ range (a + 1), X (i + 1) ^ b).coeff m,
      Filter.eventually_atTop.2 ⟨m i, fun k hk => ?_⟩⟩
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [sum_range_succ, coeff_add, ih, X_pow_eq_monomial, coeff_monomial_mul', if_neg, add_zero]
      intro h
      have := h i
      rw [Finsupp.single_eq_same] at this
      omega

end QSystem

end Published2.FermionicTests
