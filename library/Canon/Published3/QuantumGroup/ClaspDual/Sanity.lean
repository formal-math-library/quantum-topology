/-
Tests for the two bases of the core subalgebra that present the clasp element.
-/
import Canon.Published3.QuantumGroup.ClaspDual
import Canon.Lemmas.Links3.QuantumGroup.RankOneClasp
import Canon.Lemmas.QuantumGroup.UhVectorClasp
import Canon.Hadic.Completion.Sanity
import Canon.QuantumGroup.UhCore.Sanity

/-!
# Tests for `H̆_i`, `e''_h(n)`, `u_h(n)` and `c''(n)`

* The Cartan elements of the fundamental weights: `H̆_i E_j - E_j H̆_i` is `d_i E_i` for `j = i` and
  `0` for `j ≠ i`; the Cartan part of the universal R-matrix is `exp ((h/2) ∑_α H_α ⊗ H̆_α / d_α)`;
  in rank one `H̆` is half of `H_α`.
* The monomials `e''_h(n)` along a one-letter word are `F^(n₃) K^(n₃) H̆^(n₂) E^(n₁)`.
* The power series `u_h(n)` is invertible; in type `A₂` the monomials `E^(n₃)` and `E^(n₁)` of the
  highest root differ by the factor `q ^ (-2)`.
* The elements `c''(n)`: `c''(0) = 1`, and for one entry `1` they are the multiples of `H̆_j`, `E_i`
  and `F_i K_i` that the clasp element asks for.
* In the tensor square of the vector representation of rank one the tensors `c'(n) ⊗ c''(n)` have
  the clasp element as their sum.
-/

noncomputable section

namespace Published3.DrinfeldJimbo.Test

open PowerSeries QuantumGroup QuantumGroup.UhCartanSanity QuantumGroup.UhCoreSanity
open scoped Kronecker

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I)

section Cartan

variable (t : k⟦X⟧)

/-- The Cartan element `H̆_i` has the commutators `(ϖ_i, α_j) E_j` with the `E_j`. -/
theorem fundamentalH_mul_E_sub (hC : C.IsFiniteType) (i j : I) :
    fundamentalH k C t i * UhB.E k C t j - UhB.E k C t j * fundamentalH k C t i =
      if i = j then C.d i • UhB.E k C t i else 0 := by
  have h : ∀ l, ((PowerSeries.C (algebraMap ℚ k
        ((C.cartan.map (Int.cast : ℤ → ℚ))⁻¹ l i)) : k⟦X⟧) • UhB.simpleRootH k C t l) *
          UhB.E k C t j -
      UhB.E k C t j * ((PowerSeries.C (algebraMap ℚ k ((C.cartan.map (Int.cast : ℤ → ℚ))⁻¹ l i)) :
        k⟦X⟧) • UhB.simpleRootH k C t l) =
      (PowerSeries.C (algebraMap ℚ k (C.d j * (C.cartan j l *
        (C.cartan.map (Int.cast : ℤ → ℚ))⁻¹ l i))) : k⟦X⟧) • UhB.E k C t j := by
    intro l
    have hs : ((C.pairing l j : ℤ) : ℚ) = C.d j * C.cartan j l := by
      rw [CartanDatum.pairing, C.symm l j]
      push_cast
      ring
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, simpleRootH_mul_E_sub,
      ← Int.cast_smul_eq_zsmul k⟦X⟧, smul_smul]
    congr 1
    rw [← mul_assoc, ← hs, map_mul, map_mul, mul_comm]
    simp
  rw [fundamentalH, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun l _ => h l, ← Finset.sum_smul, ← map_sum, ← map_sum,
    ← Finset.mul_sum, sum_cartan_mul_inv C hC]
  by_cases hij : i = j
  · subst hij
    simp [Nat.cast_smul_eq_nsmul]
  · simp [hij, Ne.symm hij]

/-- The Cartan part `D` of the universal R-matrix is `exp ((h/2) ∑_α H_α ⊗ H̆_α / d_α)`. -/
theorem diagonalPart_eq (hC : C.IsFiniteType) :
    (UhB.diagonalPart k C t hC : Hadic.completedTensor k (UhB k C t) (UhB k C t)) =
      Hadic.exp k ((X * t : k⟦X⟧) • ∑ i, (PowerSeries.C (algebraMap ℚ k (1 / C.d i)) : k⟦X⟧) •
        Hadic.tmul k (UhB.simpleRootH k C t i) (fundamentalH k C t i)) := by
  have hd : ∀ l, (C.d l : ℚ) ≠ 0 := fun l => by exact_mod_cast (C.d_pos l).ne'
  have h : ∀ i, (PowerSeries.C (algebraMap ℚ k (1 / C.d i)) : k⟦X⟧) •
        Hadic.tmul k (UhB.simpleRootH k C t i) (fundamentalH k C t i) =
      ∑ j, (PowerSeries.C (algebraMap ℚ k (C.d i * UhB.rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
        Hadic.tmul k (UhB.H k C t i) (UhB.H k C t j) := fun i => by
    have hs : ∀ l, UhB.simpleRootH k C t l =
        (PowerSeries.C (algebraMap ℚ k (C.d l)) : k⟦X⟧) • UhB.H k C t l := fun l => by
      rw [UhB.simpleRootH, map_natCast, map_natCast, Nat.cast_smul_eq_nsmul]
    rw [fundamentalH, Hadic.tmul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hs, hs, Hadic.tmul_smul, Hadic.tmul_smul, Hadic.smul_tmul, smul_smul, smul_smul, smul_smul,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul, inv_cartan_eq]
    congr 3
    field_simp [hd i]
  simp only [h]
  rfl

/-- With the one family `n₂ = p • e_j` the monomial `e''_h(n)` is the power `H̆_j ^ p`. -/
theorem dualPBWElement_cartan (w : List I) (j : I) (p : ℕ) :
    dualPBWElement k C t w (0, Finsupp.single j p, 0) = fundamentalH k C t j ^ p := by
  have h := Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ j)
    (fun i => fundamentalH k C t i ^ (Finsupp.single j p) i)
    (pairwise_commute_fundamentalH_pow k C t _)
  have h1 := Finset.noncommProd_eq_pow_card (Finset.univ.erase j)
    (fun i => fundamentalH k C t i ^ (Finsupp.single j p) i)
    (fun _ _ _ _ hxy => pairwise_commute_fundamentalH_pow k C t _ (Finset.mem_univ _)
      (Finset.mem_univ _) hxy) 1 fun i hi => by
        simp [(Finset.ne_of_mem_erase hi).symm]
  rw [dualPBWElement, pbwElement_zero, one_mul, mul_one]
  refine h.symm.trans ?_
  rw [h1, one_pow, mul_one, Finsupp.single_eq_same]

/-- The monomial `e''_h(0)` is `1`. -/
theorem dualPBWElement_zero (w : List I) : dualPBWElement k C t w (0, 0, 0) = 1 := by
  have h := Finset.noncommProd_eq_pow_card Finset.univ (fun i => fundamentalH k C t i ^ 0)
    (pairwise_commute_fundamentalH_pow k C t 0) 1 fun i _ => pow_zero _
  rw [dualPBWElement, pbwElement_zero, one_mul, mul_one]
  exact h.trans (one_pow _)

/-- The monomials `e''_h(n)` along a one-letter word. -/
theorem dualPBWElement_singleton (i : I) (n : (Fin 1 → ℕ) × (I →₀ ℕ) × (Fin 1 → ℕ)) :
    dualPBWElement k C t [i] n =
      dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) (n.2.2 0) *
        ((UhB.K k C t i ^ n.2.2 0 : (UhB k C t)ˣ) : UhB k C t) *
        dualPBWElement k C t [i] (0, n.2.1, 0) *
        dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) (n.1 0) := by
  have h1 : UhB.pbwElement k C t [i] (0, 0, 0) = 1 := pbwElement_zero k C t [i]
  rw [dualPBWElement, dualPBWElement, h1, one_mul, mul_one, pbwElement_singleton,
    pbwElement_singleton]
  simp [dividedPower_zero, cartanMonomial_zero]

variable [Subsingleton I]

/-- In rank one the Cartan element of the fundamental weight is half that of the simple root. -/
theorem fundamentalH_rankOne (i : I) :
    fundamentalH k C t i =
      (PowerSeries.C (algebraMap ℚ k (1 / 2)) : k⟦X⟧) • UhB.simpleRootH k C t i := by
  have h : (C.cartan.map (Int.cast : ℤ → ℚ))⁻¹ i i = 1 / 2 := by
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Matrix.map_apply, C.cartan_diag]
    norm_num
  rw [fundamentalH, Fintype.sum_subsingleton _ i, h]

/-- The powers of `H̆` in the vector representation of rank one. -/
theorem rankOneRep_fundamentalH_pow (i : I) (p : ℕ) :
    UhB.rankOneRep k C t (fundamentalH k C t i ^ p) =
      Matrix.diagonal ![(PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) ^ p,
        (-PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) ^ p] := by
  have e : UhB.rankOneRep k C t (fundamentalH k C t i) =
      Matrix.diagonal ![(PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧),
        (-PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧)] := by
    have h : (algebraMap ℚ k (C.d i / 2)) = algebraMap ℚ k (1 / 2) * (C.d i : k) := by
      rw [div_eq_mul_one_div, map_mul, map_natCast, mul_comm]
    rw [fundamentalH_rankOne, UhB.simpleRootH, map_smul, map_nsmul, UhB.rankOneRep_H, h]
    ext a b : 1
    fin_cases a <;> fin_cases b <;> simp
  rw [map_pow, e, Matrix.diagonal_pow]
  congr 1
  ext a : 1
  fin_cases a <;> simp

/-- The values of the monomials `e''_h(n)` in the vector representation of rank one. -/
theorem rankOneRep_dualPBWElement (i : I) (a p b : ℕ) :
    UhB.rankOneRep k C t (dualPBWElement k C t [i] (triple i a p b)) =
      UhB.rankOneRep k C t (dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) b) *
        !![((UhB.q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) ^ b *
            (PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) ^ p, 0;
          0, (((UhB.q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ b *
            (-PowerSeries.C (algebraMap ℚ k (C.d i / 2)) : k⟦X⟧) ^ p] *
        UhB.rankOneRep k C t (dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) a) := by
  have h0 : dualPBWElement k C t [i] (0, Finsupp.single i p, 0) = fundamentalH k C t i ^ p :=
    dualPBWElement_cartan k C t [i] i p
  rw [dualPBWElement_singleton, h0, map_mul, map_mul, map_mul, rankOneRep_fundamentalH_pow,
    mul_assoc (UhB.rankOneRep k C t _), rankOneRep_K_pow_mul]

end Cartan

section Unit

omit [Fintype I] [DecidableEq I] in
/-- The number `u''_h(m) h^{‖m‖}` is `∏_r v_r ^ (-m_r²) (q_r; q_r)_(m_r)`. -/
theorem X_pow_mul_root (w : List I) (m : Fin w.length → ℕ) :
    (X : k⟦X⟧) ^ (2 * ∑ r, m r) * claspUnit.root k C w m =
      ∏ r, (((UhB.q k (UhSqrt.parameter k) ^ C.d (w.get r)) ^ (-((m r : ℤ) ^ 2)) : k⟦X⟧ˣ) : k⟦X⟧) *
        ∏ j ∈ Finset.range (m r), (1 - (((UhB.q k (UhSqrt.parameter k) ^ C.d (w.get r)) ^
          (2 * (j + 1)) : k⟦X⟧ˣ) : k⟦X⟧)) := by
  rw [claspUnit.root, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h : ∀ j : ℕ, (UhB.q k (UhSqrt.parameter k) ^ C.d (w.get r)) ^ (2 * (j + 1)) =
      UhB.q k (UhSqrt.parameter k) ^ ((C.d (w.get r) * (2 * (j + 1)) : ℕ) : ℤ) := fun j => by
    rw [zpow_natCast, ← pow_mul]
  have h2 : ((X : k⟦X⟧) ^ 2) ^ m r = ∏ _j ∈ Finset.range (m r), X ^ 2 := by
    rw [Finset.prod_const, Finset.card_range]
  rw [mul_left_comm, pow_mul, h2, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [h, X_sq_mul_shift]

omit [Fintype I] [DecidableEq I] in
/-- The constant coefficient of `u''_h(m)` is `∏_r ∏_(j < m_r) (-d_r (j + 1))`. -/
theorem constantCoeff_root (w : List I) (m : Fin w.length → ℕ) :
    constantCoeff (claspUnit.root k C w m) =
      algebraMap ℚ k (∏ r, ∏ j ∈ Finset.range (m r), -(C.d (w.get r) * ((j : ℚ) + 1))) := by
  rw [claspUnit.root, map_prod, map_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [map_mul, map_prod, map_prod, ← zpow_natCast, ← zpow_mul, UhB.constantCoeff_q_zpow, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, ← zpow_natCast, ← zpow_mul, map_sub,
    coeff_two_q_zpow, coeff_one]
  rw [if_neg (by norm_num), zero_sub, ← map_neg]
  congr 1
  push_cast
  ring

omit [DecidableEq I] in
/-- The power series `u_h(n)` is invertible. -/
theorem isUnit_claspUnit (w : List I) (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) :
    IsUnit (claspUnit k C w n) := by
  have hd : ∀ i, (C.d i : ℚ) ≠ 0 := fun i => by exact_mod_cast (C.d_pos i).ne'
  have hr : ∀ m : Fin w.length → ℕ, IsUnit (claspUnit.root k C w m) := fun m => by
    refine isUnit_iff_constantCoeff.2 ?_
    rw [constantCoeff_root]
    refine (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun r _ =>
      Finset.prod_ne_zero_iff.2 fun j _ => neg_ne_zero.2 (mul_ne_zero (hd _) ?_))).map _
    positivity
  refine (((Units.isUnit _).mul (hr _)).mul ?_).mul (hr _)
  refine ((isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => ?_)).map
    (algebraMap ℚ k)).map (PowerSeries.C (R := k))
  exact div_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (pow_ne_zero _ (hd i)))

omit [Fintype I] [DecidableEq I] in
/-- For `m = 0` the power series `u''_h(m)` is `1`. -/
theorem root_zero (w : List I) : claspUnit.root k C w 0 = 1 := by
  simp [claspUnit.root]

omit [Fintype I] [DecidableEq I] in
/-- For a one-letter word and `m = 1` the power series `u''_h(m) h` is `v_i⁻¹ - v_i`. -/
theorem X_sq_mul_root_singleton (i : I) :
    X ^ 2 * claspUnit.root k C [i] (fun _ => 1) =
      (((UhB.q k (UhSqrt.parameter k) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) -
        ((UhB.q k (UhSqrt.parameter k) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) := by
  have h := X_pow_mul_root k C [i] (fun _ => 1)
  have e : 2 * (∑ _r : Fin [i].length, 1) = 2 := rfl
  rw [e] at h
  rw [h]
  change ∏ r : Fin 1, _ = _
  rw [Fin.prod_univ_one]
  simp only [Nat.cast_one, one_pow, zpow_neg, zpow_one, Finset.prod_range_one, zero_add, mul_one]
  rw [mul_sub, mul_one, ← Units.val_mul, pow_two (UhB.q k _ ^ _), inv_mul_cancel_left]
  rfl

end Unit

section Values

/-- The element `c''(0)` is `1`. -/
theorem claspDual_zero (w : List I) : claspDual k C w (0, 0, 0) = 1 := by
  rw [claspDual, claspUnit, dualPBWElement_zero, root_zero]
  simp

/-- For `n₂ = e_j` and `n₁ = n₃ = 0` the element `c''(n)` is `-(√h / d_j) H̆_j`. -/
theorem claspDual_cartan (w : List I) (j : I) :
    claspDual k C w (0, Finsupp.single j 1, 0) =
      -((PowerSeries.C (algebraMap ℚ k (1 / C.d j)) * X : k⟦X⟧) •
        fundamentalH k C (UhSqrt.parameter k) j) := by
  have h : (∏ i, (-1 : ℚ) ^ (Finsupp.single j 1 : I →₀ ℕ) i /
      (((Finsupp.single j 1 : I →₀ ℕ) i).factorial *
        (C.d i : ℚ) ^ (Finsupp.single j 1 : I →₀ ℕ) i)) = -(1 / C.d j) := by
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [Finsupp.single_eq_of_ne hi]) (by simp)]
    simp [neg_div]
  rw [claspDual, claspUnit, dualPBWElement_cartan, pow_one, h, ← neg_smul]
  congr 1
  simp [root_zero]

/-- Along a one-letter word, for `n₁ = 1` and `n₂ = n₃ = 0` the element `√h c''(n)` is
`(v_i⁻¹ - v_i) E_i`. -/
theorem X_smul_claspDual_E (i : I) :
    (X : k⟦X⟧) • claspDual k C [i] (fun _ => 1, 0, 0) =
      ((((UhB.q k (UhSqrt.parameter k) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) -
        ((UhB.q k (UhSqrt.parameter k) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧)) •
          UhB.E k C (UhSqrt.parameter k) i := by
  have h : dualPBWElement k C (UhSqrt.parameter k) [i] (fun _ => 1, 0, 0) =
      UhB.E k C (UhSqrt.parameter k) i := by
    refine (dualPBWElement_singleton k C (UhSqrt.parameter k) i (fun _ => 1, 0, 0)).trans ?_
    rw [show dualPBWElement k C (UhSqrt.parameter k) [i] (0, 0, 0) = 1 from
      dualPBWElement_zero k C _ [i]]
    simp [dividedPower_zero, dividedPower_one]
  rw [← X_sq_mul_root_singleton, claspDual, claspUnit, smul_smul, h]
  congr 1
  simp [root_zero]
  ring

omit [DecidableEq I] in
/-- Along a one-letter word the factors of `E^(n₃)` and `E^(n₁)` for the exponent `1` differ by
`q ^ (-(ρ, α_i)) = v_i ^ (-2)`. -/
theorem claspUnit_singleton (i : I) :
    claspUnit k C [i] (0, 0, fun _ => 1) =
      (((UhB.q k (UhSqrt.parameter k) ^ C.d i)⁻¹ ^ 2 : k⟦X⟧ˣ) : k⟦X⟧) *
        claspUnit k C [i] (fun _ => 1, 0, 0) := by
  have h1 : (∑ j, (∑ r : Fin [i].length, (fun _ => 1 : Fin 1 → ℕ) r • C.wordRoot [i] r) j *
      (C.d j : ℤ)) = C.d i := by
    change (∑ j, (∑ r : Fin 1, 1 • C.wordRoot [i] r) j * (C.d j : ℤ)) = _
    rw [Fin.sum_univ_one, wordRoot_singleton, Finset.sum_eq_single i
      (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj]) (by simp)]
    simp
  have h2 : UhB.q k (UhSqrt.parameter k) ^ (-2 * (C.d i : ℤ)) =
      (UhB.q k (UhSqrt.parameter k) ^ C.d i)⁻¹ ^ 2 := by
    rw [inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    ring
  rw [claspUnit, claspUnit, h1, h2, root_zero]
  simp

/-- Along a one-letter word, for `n₃ = 1` and `n₁ = n₂ = 0` the element `√h c''(n)` is
`v_i⁻² (v_i⁻¹ - v_i) F_i K_i`. -/
theorem X_smul_claspDual_F (i : I) :
    (X : k⟦X⟧) • claspDual k C [i] (0, 0, fun _ => 1) =
      ((((UhB.q k (UhSqrt.parameter k) ^ C.d i)⁻¹ ^ 2 : k⟦X⟧ˣ) : k⟦X⟧) *
        ((((UhB.q k (UhSqrt.parameter k) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) -
          ((UhB.q k (UhSqrt.parameter k) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧))) •
            (UhB.F k C (UhSqrt.parameter k) i * UhB.K k C (UhSqrt.parameter k) i) := by
  have h : dualPBWElement k C (UhSqrt.parameter k) [i] (0, 0, fun _ => 1) =
      UhB.F k C (UhSqrt.parameter k) i * UhB.K k C (UhSqrt.parameter k) i := by
    refine (dualPBWElement_singleton k C (UhSqrt.parameter k) i (0, 0, fun _ => 1)).trans ?_
    rw [show dualPBWElement k C (UhSqrt.parameter k) [i] (0, 0, 0) = 1 from
      dualPBWElement_zero k C _ [i]]
    simp [dividedPower_zero, dividedPower_one]
  rw [← X_sq_mul_root_singleton, claspDual, claspUnit_singleton, claspUnit, smul_smul, h]
  congr 1
  simp [root_zero]
  ring

/-- In type `A₂` the monomials `E^(n₃)` and `E^(n₁)` of the highest root `α_0 + α_1` differ by the
factor `q ^ (-2)`. -/
theorem claspUnit_typeA2 :
    claspUnit k (CartanDatum.typeA 2) [0, 1, 0] (0, 0, ![0, 1, 0]) =
      ((UhB.q k (UhSqrt.parameter k) ^ (-4 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) *
        claspUnit k (CartanDatum.typeA 2) [0, 1, 0] (![0, 1, 0], 0, 0) := by
  have h : (∑ i, (∑ r : Fin ([0, 1, 0] : List (Fin 2)).length, (![0, 1, 0] : Fin 3 → ℕ) r •
      (CartanDatum.typeA 2).wordRoot [0, 1, 0] r) i * ((CartanDatum.typeA 2).d i : ℤ)) = 2 := by
    have h1 : (∑ r : Fin ([0, 1, 0] : List (Fin 2)).length, (![0, 1, 0] : Fin 3 → ℕ) r •
        (CartanDatum.typeA 2).wordRoot [0, 1, 0] r) = Finsupp.single 0 1 + Finsupp.single 1 1 := by
      refine (Fin.sum_univ_three _).trans ?_
      rw [typeA2_wordRoot.2.1]
      simp
    rw [h1, Fin.sum_univ_two]
    simp
    rfl
  rw [claspUnit, claspUnit, root_zero, h]
  simp

end Values

section Clasp

variable [Subsingleton I]

omit [Fintype I] [DecidableEq I] [Algebra ℚ k] in
/-- A family indexed by the triples `n` that vanishes when the entry of `n₁` or of `n₃` is at least
`2` is summed along the four lines on which `n₂` varies. -/
theorem hasSum_of_lines (i : I) {V : Type*} [AddCommGroup V]
    [Module k⟦X⟧ V] {x : (Fin 1 → ℕ) × (I →₀ ℕ) × (Fin 1 → ℕ) → V} {s : ℕ → ℕ → V}
    (h0 : ∀ n, 2 ≤ n.1 0 ∨ 2 ≤ n.2.2 0 → x n = 0)
    (h : ∀ a b : ℕ, a < 2 → b < 2 → Hadic.HasSum k
      (fun p : ℕ => x (triple i a p b)) (s a b)) :
    Hadic.HasSum k x (s 0 0 + s 0 1 + s 1 0 + s 1 1) := by
  have hy : ∀ a b : ℕ, a < 2 → b < 2 → Hadic.HasSum k
      (fun n => if n.1 0 = a ∧ n.2.2 0 = b then x n else 0) (s a b) := by
    intro a b ha hb
    refine Hadic.hasSum_of_comp_injective k
      (φ := fun p : ℕ => triple i a p b) (fun p q hpq => ?_) (fun n hn => ?_) ?_
    · exact Finsupp.single_injective i (Prod.ext_iff.1 (Prod.ext_iff.1 hpq).2).1
    · refine if_neg fun hab => hn ⟨n.2.1 i, ?_⟩
      conv_rhs => rw [eq_triple i n, hab.1, hab.2]
    · convert h a b ha hb using 1
      funext p
      simp
  have hx : x = (((fun n => if n.1 0 = 0 ∧ n.2.2 0 = 0 then x n else 0) +
      fun n => if n.1 0 = 0 ∧ n.2.2 0 = 1 then x n else 0) +
      fun n => if n.1 0 = 1 ∧ n.2.2 0 = 0 then x n else 0) +
      fun n => if n.1 0 = 1 ∧ n.2.2 0 = 1 then x n else 0 := by
    funext n
    have h2 := h0 n
    simp only [Pi.add_apply]
    generalize n.1 0 = a at *
    generalize n.2.2 0 = b at *
    rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp_all
  rw [hx]
  exact (((hy 0 0 (by norm_num) (by norm_num)).add k (hy 0 1 (by norm_num) (by norm_num))).add k
    (hy 1 0 (by norm_num) (by norm_num))).add k (hy 1 1 (by norm_num) (by norm_num))

omit [Fintype I] in
/-- The values of the monomials `e_h(n)` in the vector representation of rank one. -/
theorem rankOneRep_pbwElement (t : k⟦X⟧) (i : I) (a p b : ℕ) :
    UhB.rankOneRep k C t (UhB.pbwElement k C t [i] (triple i a p b)) =
      UhB.rankOneRep k C t (dividedPowerB (UhB.q k t ^ C.d i) (UhB.F k C t i) a) *
        !![((UhB.q k t ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) ^ a * (C.d i : k⟦X⟧) ^ p, 0;
          0, (((UhB.q k t ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ a * (-(C.d i : k⟦X⟧)) ^ p] *
        UhB.rankOneRep k C t (dividedPowerB (UhB.q k t ^ C.d i) (UhB.E k C t i) b) := by
  rw [pbwElement_singleton, map_mul, map_mul, map_mul,
    rankOneRep_cartanMonomial, mul_assoc (UhB.rankOneRep k C t _),
    rankOneRep_K_pow_mul]

omit [DecidableEq I] in
/-- The coefficient of the clasp element in rank one. -/
theorem clasp_scalar (i : I) (a p b : ℕ) :
    (X : k⟦X⟧) ^ (a + p + b) * (claspUnit k C [i] (triple i a p b) * X ^ (a + p + b)) =
      (((UhB.q k (UhSqrt.parameter k) ^ C.d i) ^ (-2 * (b : ℤ)) : k⟦X⟧ˣ) : k⟦X⟧) *
        (X ^ (2 * a) * claspUnit.root k C [i] fun _ => a) *
        (X ^ (2 * b) * claspUnit.root k C [i] fun _ => b) *
        (PowerSeries.C (algebraMap ℚ k (1 / p.factorial)) *
          (PowerSeries.C (algebraMap ℚ k (-1 / C.d i)) * X ^ 2) ^ p) := by
  have h1 : (∑ j, (∑ r : Fin [i].length, (fun _ => b : Fin 1 → ℕ) r • C.wordRoot [i] r) j *
      (C.d j : ℤ)) = b * C.d i := by
    rw [Fintype.sum_subsingleton _ i]
    change (∑ r : Fin 1, b • C.wordRoot [i] r) i * (C.d i : ℤ) = _
    rw [Fin.sum_univ_one, wordRoot_singleton]
    simp
  have h2 : (∏ j, (-1 : ℚ) ^ (Finsupp.single i p) j /
      (((Finsupp.single i p) j).factorial * (C.d j : ℚ) ^ (Finsupp.single i p) j)) =
      1 / p.factorial * (-1 / C.d i) ^ p := by
    rw [Fintype.prod_subsingleton _ i, Finsupp.single_eq_same, div_pow]
    ring
  rw [claspUnit, h1, h2, map_mul, map_mul, map_pow, map_pow]
  have h3 : UhB.q k (UhSqrt.parameter k) ^ (-2 * ((b : ℤ) * C.d i)) =
      (UhB.q k (UhSqrt.parameter k) ^ C.d i) ^ (-2 * (b : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  rw [h3]
  ring

/-- The value of `c'(n) ⊗ c''(n)` in the tensor square of the vector representation of rank one. -/
theorem clasp_term (i : I) (a p b : ℕ) :
    Hadic.tensorRep k (UhB.rankOneRep k C (UhSqrt.parameter k))
        (UhB.rankOneRep k C (UhSqrt.parameter k))
        (Hadic.tmul k ((X : k⟦X⟧) ^ (a + p + b) • UhB.pbwElement k C (UhSqrt.parameter k) [i]
            (triple i a p b))
          (claspDual k C [i] (triple i a p b))) =
      ((X : k⟦X⟧) ^ (a + p + b) * (claspUnit k C [i] (triple i a p b) * X ^ (a + p + b))) •
        (UhB.rankOneRep k C (UhSqrt.parameter k) (UhB.pbwElement k C (UhSqrt.parameter k) [i]
            (triple i a p b)) ⊗ₖ
          UhB.rankOneRep k C (UhSqrt.parameter k) (dualPBWElement k C (UhSqrt.parameter k) [i]
            (triple i a p b))) := by
  have e : (∑ _r : Fin [i].length, a) + ((Finsupp.single i p).sum fun _ m => m) +
      (∑ _r : Fin [i].length, b) = a + p + b := by
    rw [Finsupp.sum_single_index rfl]
    simp
  rw [Hadic.tensorRep_tmul, claspDual, e, map_smul, map_smul, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul]

/-- In the tensor square of the vector representation of rank one, the tensors `c'(n) ⊗ c''(n)` have
the sum `c`. -/
theorem hasSum_clasp (hC : C.IsFiniteType) (i : I) :
    Hadic.HasSum k (fun n : (Fin 1 → ℕ) × (I →₀ ℕ) × (Fin 1 → ℕ) =>
      Hadic.tensorRep k (UhB.rankOneRep k C (UhSqrt.parameter k))
        (UhB.rankOneRep k C (UhSqrt.parameter k))
        (Hadic.tmul k ((X : k⟦X⟧) ^ (n.1 0 + n.2.1 i + n.2.2 0) •
            UhB.pbwElement k C (UhSqrt.parameter k) [i] n) (claspDual k C [i] n)))
      (Hadic.tensorRep k (UhB.rankOneRep k C (UhSqrt.parameter k))
        (UhB.rankOneRep k C (UhSqrt.parameter k))
        (Hadic.claspElement k (UhB.antipode k C (UhSqrt.parameter k))
          (UhB.rMatrixOp k C (UhSqrt.parameter k) hC [i]))) := by
  rw [UhB.tensorRep_claspElement_rMatrixOp_singleton]
  set v : k⟦X⟧ := ((UhB.q k (UhSqrt.parameter k) ^ C.d i : k⟦X⟧ˣ) : k⟦X⟧) with hv
  set v' : k⟦X⟧ := (((UhB.q k (UhSqrt.parameter k) ^ C.d i)⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) with hv'
  have key := hasSum_of_lines k i
    (x := fun n : (Fin 1 → ℕ) × (I →₀ ℕ) × (Fin 1 → ℕ) =>
      Hadic.tensorRep k (UhB.rankOneRep k C (UhSqrt.parameter k))
        (UhB.rankOneRep k C (UhSqrt.parameter k))
        (Hadic.tmul k ((X : k⟦X⟧) ^ (n.1 0 + n.2.1 i + n.2.2 0) •
            UhB.pbwElement k C (UhSqrt.parameter k) [i] n) (claspDual k C [i] n)))
    (s := fun a b => if a = 0 ∧ b = 0 then
        v' • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ !![1, 0; 0, 0] +
          !![0, 0; 0, 1] ⊗ₖ !![0, 0; 0, 1]) +
        v • ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ !![0, 0; 0, 1] +
          !![0, 0; 0, 1] ⊗ₖ !![1, 0; 0, 0])
      else if a = 0 then
        (-(v' ^ 2 * (v - v'))) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ !![0, 0; 1, 0])
      else if b = 0 then
        (-(v - v')) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ !![0, 1; 0, 0])
      else (v' * (v - v') ^ 2) •
        ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ !![0, 0; 0, 1]))
    (fun n h2 => ?_) (fun a b ha hb => ?_)
  · convert key using 1
    simp only [and_self, if_true, one_ne_zero, and_false, false_and, if_false]
    ext ⟨x, y⟩ ⟨z, w⟩ : 1
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp
    ring
  · have h3 : UhB.rankOneRep k C (UhSqrt.parameter k)
        (UhB.pbwElement k C (UhSqrt.parameter k) [i] n) = 0 := by
      rw [eq_triple i n, rankOneRep_pbwElement, (rankOneRep_dividedPower k C _ i _).1,
        (rankOneRep_dividedPower k C _ i _).2]
      rcases h2 with h2 | h2
      · rw [if_neg (by omega), if_neg (by omega), zero_mul, zero_mul]
      · rw [if_neg (c := n.2.2 0 = 0) (by omega), if_neg (c := n.2.2 0 = 1) (by omega), mul_zero]
    rw [Hadic.tensorRep_tmul, map_smul, h3, smul_zero, Matrix.zero_kronecker]
  · have hu : PowerSeries.C (algebraMap ℚ k (-1 / C.d i)) * (C.d i : k⟦X⟧) = -1 := by
      have hd : (C.d i : ℚ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
      have h := congrArg (fun z => (PowerSeries.C (algebraMap ℚ k z) : k⟦X⟧))
        (div_mul_cancel₀ (-1 : ℚ) hd)
      simpa using h
    simp only [Finsupp.single_eq_same]
    simp_rw [clasp_term, clasp_scalar, rankOneRep_pbwElement, rankOneRep_dualPBWElement,
      (rankOneRep_dividedPower k C _ i _).1, (rankOneRep_dividedPower k C _ i _).2]
    obtain ⟨hs1, hs2⟩ := hasSum_exp k (C.d i)
    rw [← hv'] at hs1
    rw [← hv] at hs2
    have hvv : v * v' = 1 := Units.mul_inv _
    have hz : (((UhB.q k (UhSqrt.parameter k) ^ C.d i) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) = v' ^ 2 := by
      rw [zpow_neg, hv', ← Units.val_pow_eq_pow_val, inv_pow]
      rfl
    have hp : ∀ p : ℕ, (PowerSeries.C (algebraMap ℚ k (-1 / C.d i)) * X ^ 2) ^ p *
        ((C.d i : k⟦X⟧) ^ p * PowerSeries.C (algebraMap ℚ k (C.d i / 2)) ^ p) =
          (-(PowerSeries.C (algebraMap ℚ k (C.d i / 2)) * X ^ 2)) ^ p := fun p => by
      rw [← mul_pow, ← mul_pow]
      congr 1
      linear_combination (PowerSeries.C (algebraMap ℚ k (C.d i / 2)) * X ^ 2) * hu
    have h0 : X ^ (2 * 0) * claspUnit.root k C [i] (fun _ => 0) = 1 := by
      rw [mul_zero, pow_zero, one_mul]
      exact root_zero k C [i]
    have h1 : X ^ (2 * 1) * claspUnit.root k C [i] (fun _ => 1) = v' - v :=
      X_sq_mul_root_singleton k C i
    interval_cases a <;> interval_cases b
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, zpow_zero, Units.val_one, one_mul, if_true, mul_one,
        pow_zero, and_self]
      have h := (hs1.map k (LinearMap.toSpanSingleton k⟦X⟧ _
          ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ !![1, 0; 0, 0] +
            !![0, 0; 0, 1] ⊗ₖ !![0, 0; 0, 1]))).add k (hs2.map k (LinearMap.toSpanSingleton k⟦X⟧ _
          ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ !![0, 0; 0, 1] +
            !![0, 0; 0, 1] ⊗ₖ !![1, 0; 0, 0])))
      convert h using 1
      · funext p
        exact cartan_kronecker hu _ p
      · simp
    · rw [h0, h1]
      simp only [Nat.cast_one, mul_one, one_ne_zero, and_false, if_false, if_true, hz, pow_zero,
        pow_one, one_mul]
      have h := hs1.map k (LinearMap.toSpanSingleton k⟦X⟧ _
          ((v' ^ 2 * (v' - v) * v) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            !![0, 0; 1, 0])))
      convert h using 1
      · funext p
        rw [LinearMap.toSpanSingleton_apply, ← hp, diagonal_mul_E, F_mul_diagonal,
          Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        ring
      · rw [LinearMap.toSpanSingleton_apply, smul_smul]
        congr 1
        linear_combination (v' ^ 2 * (v - v')) * hvv
    · rw [h0, h1]
      simp only [Nat.cast_zero, mul_zero, zpow_zero, Units.val_one, one_ne_zero, false_and,
        if_false, if_true, pow_zero, pow_one, one_mul, mul_one]
      have h := hs1.map k (LinearMap.toSpanSingleton k⟦X⟧ _
          (((v' - v) * v) • ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ !![0, 1; 0, 0])))
      convert h using 1
      · funext p
        rw [LinearMap.toSpanSingleton_apply, ← hp, diagonal_mul_E, F_mul_diagonal,
          Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        ring
      · rw [LinearMap.toSpanSingleton_apply, smul_smul]
        congr 1
        linear_combination (v - v') * hvv
    · rw [h1]
      simp only [Nat.cast_one, mul_one, one_ne_zero, and_false, if_false, if_true, hz, pow_one]
      have h := hs1.map k (LinearMap.toSpanSingleton k⟦X⟧ _
          ((v' ^ 2 * (v' - v) ^ 2 * v ^ 2) • ((!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) k⟦X⟧) ⊗ₖ
            !![0, 0; 0, 1])))
      convert h using 1
      · funext p
        rw [LinearMap.toSpanSingleton_apply, ← hp, F_mul_diagonal, F_mul_diagonal, smul_mul_assoc,
          smul_mul_assoc, F_mul_E, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
          smul_smul, smul_smul]
        congr 1
        ring
      · rw [LinearMap.toSpanSingleton_apply, smul_smul]
        congr 1
        linear_combination -(v' * (v - v') ^ 2) * (v * v' + 1) * hvv

end Clasp

end Published3.DrinfeldJimbo.Test

end
