/-
Tests for the weight basis of the representations `V_n` of the h-adic quantum group of `sl₂`.
-/
import Mathlib.LinearAlgebra.StdBasis
import Canon.QuantumGroup.UhWeightBasis
import Canon.Lemmas.QuantumGroup.UhStandardHighestWeight
import Canon.Lemmas.QuantumGroup.UhHighestWeightString

/-!
# Tests for `QuantumGroup.UhB.weightBasis`

Throughout, `v = e^{h/2}` is `q k (halfParameter k)` and `q = v²`.

* The elements `F̃^(m)`: `F̃^(0) = 1`, `F̃^(1) = F K`; the first form of the source,
  `F̃^(m) = F^m K^m / [m]_q!` with `[j]_q = (q^j - 1) / (q - 1)`, cleared of denominators; the
  link with `QuantumGroup.twistedDividedPower`.
* Values of the family, for a highest weight vector `v₀` (the hypothesis `hv`): `v_0 = v₀`,
  `v_1 = F K v₀`, `v_i = F̃^(i) v₀` for `0 ≤ i ≤ n`, and `v_i = 0` for `i < 0` and for `i > n`;
  the value does not depend on the proof `hv`.
* For every highest weight vector `v₀`, over a field of characteristic zero: `v₀ ≠ 0`,
  `F^(n+1) v₀ = 0`, and `v_0, …, v_n` is a basis of the module
  (`QuantumGroup.UhB.exists_basis_weightBasis`); the modules of two such vectors of the same
  weight are isomorphic as representations, weight basis to weight basis
  (`QuantumGroup.UhB.exists_linearEquiv_weightBasis`), and each is isomorphic to the
  representation of rank `n + 1` by matrices (`QuantumGroup.UhB.exists_linearEquiv_std`): the
  conditions determine the module, without irreducibility.
* The three formulas of the source, for every highest weight vector `v₀`, all integers `i` and
  all `m ≥ 0`: `K^(±1) v_i = v^(±(n-2i)) v_i`; `e^m v_i = {n-i+m}_{q,m} v_(i-m)` with
  `e = (v - v⁻¹) E`; `F̃^(m) v_i = q^(-mi) [i+m; m]_q v_(i+m)`, the `q`-binomial being the
  quotient of `{i+m}_{q,m}` by `{m}_{q,m}`.
* The source's case: in the representation of rank `n + 1` by matrices, the first basis vector
  `e_0` is a highest weight vector (`QuantumGroup.UhB.isHighestWeightVector_stdVec_zero`), and
  `v_i = v^(ni - i(i-1)/2) e_i` (`QuantumGroup.UhB.exists_weightBasis_std`); in particular for
  `V_1` and `v₀ = (1, 0)` the basis is `(1, 0)`, `(0, v)`.
* Vectors that are not of highest weight: the second basis vector of `V_1`, on which `E` does
  not vanish; and the first basis vector of `V_n` for a weight other than `n`.
-/

namespace QuantumGroup

namespace UhB

open PowerSeries

section Values

variable (k : Type*) [CommRing k] [Algebra ℚ k]

/-- `F̃^(0) = 1`. -/
theorem tildeF_zero : tildeF k 0 = 1 := by
  simp [tildeF]

/-- `F̃^(1) = F K`. -/
theorem tildeF_one :
    tildeF k 1 = F k (CartanDatum.typeA 1) (halfParameter k) 0 *
      (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
        UhB k (CartanDatum.typeA 1) (halfParameter k)) := by
  simp [tildeF]

/-- `F̃^(m)` is the twisted divided power of `F` and `K` at `v`. -/
theorem tildeF_eq_twistedDividedPower (m : ℕ) :
    tildeF k m = twistedDividedPower (q k (halfParameter k))
      (F k (CartanDatum.typeA 1) (halfParameter k) 0)
      (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
        UhB k (CartanDatum.typeA 1) (halfParameter k)) m :=
  rfl

/-- The first form of the source: `F̃^(m) = F^m K^m / [m]_q!` with `[j]_q = (q^j - 1) / (q - 1)`
and `q = v²`; cleared of denominators, `(q - 1) ⋯ (q^m - 1) F̃^(m) = (q - 1)^m F^m K^m`. -/
theorem prod_smul_tildeF (m : ℕ) :
    (∏ j ∈ Finset.range m,
        ((((q k (halfParameter k) ^ 2) ^ (j + 1) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1)) • tildeF k m =
      (((q k (halfParameter k) ^ 2 : (k⟦X⟧)ˣ) : k⟦X⟧) - 1) ^ m •
        (F k (CartanDatum.typeA 1) (halfParameter k) 0 ^ m *
          (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
            UhB k (CartanDatum.typeA 1) (halfParameter k)) ^ m) := by
  have hu := isUnit_qFactorial_q_pow k (halfParameter k) 1 m
  rw [pow_one] at hu
  exact prod_smul_twistedDividedPower _ hu _ _

variable {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
  (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (n : ℕ) (v₀ : V)
  (hv : IsHighestWeightVector k ρ n v₀)

/-- `v_0 = v₀`. -/
theorem weightBasis_zero : weightBasis k ρ n v₀ hv 0 = v₀ := by
  rw [weightBasis, if_pos ⟨le_rfl, Int.natCast_nonneg n⟩, Int.toNat_zero, tildeF_zero, map_one,
    Module.End.one_apply]

/-- `v_j = F̃^(j) v₀` for `0 ≤ j ≤ n`. -/
theorem weightBasis_natCast {j : ℕ} (hj : j ≤ n) :
    weightBasis k ρ n v₀ hv j = ρ (tildeF k j) v₀ := by
  rw [weightBasis, if_pos ⟨Int.natCast_nonneg j, Int.ofNat_le.2 hj⟩, Int.toNat_natCast]

/-- `v_1 = F K v₀` for `n ≥ 1`. -/
theorem weightBasis_one (hn : 1 ≤ n) :
    weightBasis k ρ n v₀ hv 1 = ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0)
      (ρ (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
        UhB k (CartanDatum.typeA 1) (halfParameter k)) v₀) := by
  have h := weightBasis_natCast k ρ n v₀ hv hn
  rw [Nat.cast_one] at h
  rw [h, tildeF_one, map_mul, Module.End.mul_apply]

/-- `v_i = 0` for `i < 0`. -/
theorem weightBasis_of_neg {i : ℤ} (hi : i < 0) : weightBasis k ρ n v₀ hv i = 0 := by
  rw [weightBasis, if_neg fun h => absurd h.1 (not_le.2 hi)]

/-- `v_i = 0` for `i > n`. -/
theorem weightBasis_of_gt {i : ℤ} (hi : (n : ℤ) < i) : weightBasis k ρ n v₀ hv i = 0 := by
  rw [weightBasis, if_neg fun h => absurd h.2 (not_le.2 hi)]

omit hv in
/-- The value does not depend on the proof that `v₀` is a highest weight vector. -/
theorem weightBasis_congr {v₀ v₀' : V} (h : v₀ = v₀') (hv : IsHighestWeightVector k ρ n v₀)
    (hv' : IsHighestWeightVector k ρ n v₀') (i : ℤ) :
    weightBasis k ρ n v₀ hv i = weightBasis k ρ n v₀' hv' i := by
  subst h
  rfl

end Values

section Formulas

variable (k : Type*) [Field k] [CharZero k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
  (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (n : ℕ) (v₀ : V)
  (hv : IsHighestWeightVector k ρ n v₀)

include hv in
/-- The module of a highest weight vector is finitely generated. -/
theorem finite_of_isHighestWeightVector : Module.Finite k⟦X⟧ V := by
  have := hv.1
  exact Module.finite_of_finrank_pos (by rw [hv.2.1]; exact Nat.succ_pos n)

include hv in
/-- The module of a highest weight vector is separated for the `h`-adic topology. -/
theorem isHausdorff_of_isHighestWeightVector : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V := by
  have := finite_of_isHighestWeightVector k ρ n v₀ hv
  rw [← PowerSeries.maximalIdeal_eq_span_X]
  infer_instance

include hv in
/-- A highest weight vector is not zero. -/
theorem ne_zero_of_isHighestWeightVector : v₀ ≠ 0 := by
  rintro rfl
  have h1 : ∀ w : V, w = 0 := fun w => by
    obtain ⟨x, rfl⟩ := hv.2.2.2.2 w
    exact map_zero _
  have : Subsingleton V := ⟨fun a b => by rw [h1 a, h1 b]⟩
  have h2 : Module.finrank k⟦X⟧ V = 0 := Module.finrank_zero_of_subsingleton
  rw [hv.2.1] at h2
  exact Nat.succ_ne_zero n h2

include hv in
/-- `K = v^H`: a highest weight vector satisfies `K v₀ = v^n v₀`. -/
theorem map_K_apply_of_isHighestWeightVector :
    ρ (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
        UhB k (CartanDatum.typeA 1) (halfParameter k)) v₀ =
      ((q k (halfParameter k) ^ (n : ℤ) : (k⟦X⟧)ˣ) : k⟦X⟧) • v₀ := by
  have := isHausdorff_of_isHighestWeightVector k ρ n v₀ hv
  have h := map_K_apply_of_map_H_apply_natCast hv.2.2.2.1
  rwa [q_pow_d_typeA_one] at h

include hv in
/-- The string of a highest weight vector ends: `F^(n+1) v₀ = 0`. -/
theorem map_F_pow_apply_eq_zero :
    ρ (F k (CartanDatum.typeA 1) (halfParameter k) 0 ^ (n + 1)) v₀ = 0 := by
  have := hv.1
  have := finite_of_isHighestWeightVector k ρ n v₀ hv
  rw [map_pow]
  exact (highestWeight_string (ne_zero_of_isHighestWeightVector k ρ n v₀ hv) hv.2.2.1
    hv.2.2.2.1 hv.2.2.2.2).1

/-- **The weight basis is a basis.**  For every highest weight vector `v₀` the vectors
`v_0, …, v_n` are a basis of the module. -/
theorem exists_basis_weightBasis :
    ∃ b : Module.Basis (Fin (n + 1)) k⟦X⟧ V, ∀ a : Fin (n + 1),
      b a = weightBasis k ρ n v₀ hv ((a : ℕ) : ℤ) := by
  have := hv.1
  have := finite_of_isHighestWeightVector k ρ n v₀ hv
  obtain ⟨b, hb⟩ := exists_basis_twistedDividedPower_apply
    (ne_zero_of_isHighestWeightVector k ρ n v₀ hv) hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
  refine ⟨b, fun a => ?_⟩
  rw [hb, weightBasis_natCast k ρ n v₀ hv (Nat.lt_succ_iff.1 a.isLt)]
  rfl

/-- **Uniqueness of `V_n`.**  The modules of two highest weight vectors of the same weight `n`
are isomorphic as representations of `U_h(sl₂)`, by an isomorphism that carries the weight basis
of the one to the weight basis of the other (at `i = 0`, the one vector to the other). -/
theorem exists_linearEquiv_weightBasis {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W]
    (σ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ W) (w₀ : W)
    (hw : IsHighestWeightVector k σ n w₀) :
    ∃ e : V ≃ₗ[k⟦X⟧] W,
      (∀ (x : UhB k (CartanDatum.typeA 1) (halfParameter k)) (v : V), e (ρ x v) = σ x (e v)) ∧
        ∀ i : ℤ, e (weightBasis k ρ n v₀ hv i) = weightBasis k σ n w₀ hw i := by
  have := hv.1
  have := finite_of_isHighestWeightVector k ρ n v₀ hv
  have := hw.1
  have := finite_of_isHighestWeightVector k σ n w₀ hw
  obtain ⟨e, he0, he⟩ := exists_linearEquiv_of_highestWeight
    (ne_zero_of_isHighestWeightVector k ρ n v₀ hv) hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
    (ne_zero_of_isHighestWeightVector k σ n w₀ hw) hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2
  refine ⟨e, he, fun i => ?_⟩
  by_cases hi : 0 ≤ i ∧ i ≤ n
  · rw [weightBasis, weightBasis, if_pos hi, if_pos hi, he, he0]
  · rw [weightBasis, weightBasis, if_neg hi, if_neg hi, map_zero]

/-- **The action of `K^(±1)`.**  For a highest weight vector `v₀`,
`K^(±1) v_i = v^(±(n-2i)) v_i` for every integer `i`. -/
theorem map_K_apply_weightBasis (i : ℤ) :
    ρ (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) (weightBasis k ρ n v₀ hv i) =
        ((q k (halfParameter k) ^ ((n : ℤ) - 2 * i) : (k⟦X⟧)ˣ) : k⟦X⟧) •
          weightBasis k ρ n v₀ hv i ∧
      ρ (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
            (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) (weightBasis k ρ n v₀ hv i) =
        ((q k (halfParameter k) ^ (-((n : ℤ) - 2 * i)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
          weightBasis k ρ n v₀ hv i := by
  have hK := map_K_apply_of_isHighestWeightVector k ρ n v₀ hv
  rw [← q_pow_d_typeA_one] at hK
  by_cases hi : 0 ≤ i ∧ i ≤ n
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
    have hj : j ≤ n := Int.ofNat_le.1 hi.2
    rw [weightBasis_natCast k ρ n v₀ hv hj]
    have h := map_K_apply_twistedDividedPower hK j
    rw [q_pow_d_typeA_one] at h
    exact h
  · rw [weightBasis, if_neg hi, map_zero, map_zero, smul_zero, smul_zero]
    exact ⟨rfl, rfl⟩

/-- **The action of `e = (v - v⁻¹) E`.**  For a highest weight vector `v₀`,
`e^m v_i = {n-i+m}_{q,m} v_(i-m)` for every integer `i` and every `m`, where
`{j}_{q,m} = (q^j - 1) (q^(j-1) - 1) ⋯ (q^(j-m+1) - 1)` and `q = v²`. -/
theorem map_e_pow_apply_weightBasis (m : ℕ) (i : ℤ) :
    ρ (((((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) -
          (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
        E k (CartanDatum.typeA 1) (halfParameter k) 0) ^ m) (weightBasis k ρ n v₀ hv i) =
      (∏ l ∈ Finset.range m,
          ((((q k (halfParameter k) ^ 2) ^ ((n : ℤ) - i + m - l) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1)) •
        weightBasis k ρ n v₀ hv (i - m) := by
  have hE := hv.2.2.1
  have hK := map_K_apply_of_isHighestWeightVector k ρ n v₀ hv
  rw [← q_pow_d_typeA_one] at hK
  by_cases hi : 0 ≤ i ∧ i ≤ n
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
    have hj : j ≤ n := Int.ofNat_le.1 hi.2
    rw [weightBasis_natCast k ρ n v₀ hv hj]
    by_cases hm : m ≤ j
    · obtain ⟨c, rfl⟩ : ∃ c, j = c + m := ⟨j - m, by omega⟩
      have h := map_smul_E_pow_apply_twistedDividedPower hE hK c m
      rw [q_pow_d_typeA_one] at h
      have e1 : ((c + m : ℕ) : ℤ) - m = (c : ℕ) := by push_cast; ring
      rw [e1, weightBasis_natCast k ρ n v₀ hv (by omega : c ≤ n)]
      refine h.trans ?_
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      congr 1
      exact val_zpow_congr _ (by push_cast; ring)
    · have h := map_smul_E_pow_apply_twistedDividedPower_of_lt hE hK (not_le.1 hm)
      rw [q_pow_d_typeA_one] at h
      rw [weightBasis_of_neg k ρ n v₀ hv (by omega), smul_zero]
      exact h
  · rw [weightBasis, if_neg hi, map_zero]
    by_cases h2 : (n : ℤ) < i - m ∨ i - m < 0
    · rcases h2 with h2 | h2
      · rw [weightBasis_of_gt k ρ n v₀ hv h2, smul_zero]
      · rw [weightBasis_of_neg k ρ n v₀ hv h2, smul_zero]
    · have h4 : ∏ l ∈ Finset.range m,
          ((((q k (halfParameter k) ^ 2) ^ ((n : ℤ) - i + m - l) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1) = 0 := by
        refine Finset.prod_eq_zero (i := ((n : ℤ) - i + m).toNat) (Finset.mem_range.2 (by omega))
          ?_
        rw [show (n : ℤ) - i + m - (((n : ℤ) - i + m).toNat : ℕ) = 0 by omega, zpow_zero,
          Units.val_one, sub_self]
      rw [h4, zero_smul]

/-- **The action of `F̃^(m)`.**  For a highest weight vector `v₀`,
`F̃^(m) v_i = q^(-mi) [i+m; m]_q v_(i+m)` for every integer `i` and every `m`, where `q = v²`
and the `q`-binomial `[i+m; m]_q` is the quotient `G` of
`{i+m}_{q,m} = (q^(i+m) - 1) ⋯ (q^(i+1) - 1)` by `{m}_{q,m} = (q^m - 1) ⋯ (q - 1)`. -/
theorem map_tildeF_apply_weightBasis (m : ℕ) (i : ℤ) (G : k⟦X⟧)
    (hG : (∏ l ∈ Finset.range m,
          ((((q k (halfParameter k) ^ 2) ^ ((m : ℤ) - l) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1)) * G =
        ∏ l ∈ Finset.range m,
          ((((q k (halfParameter k) ^ 2) ^ (i + m - l) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1)) :
    ρ (tildeF k m) (weightBasis k ρ n v₀ hv i) =
      ((((q k (halfParameter k) ^ 2) ^ (-((m : ℤ) * i)) : (k⟦X⟧)ˣ) : k⟦X⟧) * G) •
        weightBasis k ρ n v₀ hv (i + m) := by
  have hF := map_F_pow_apply_eq_zero k ρ n v₀ hv
  have hK := map_K_apply_of_isHighestWeightVector k ρ n v₀ hv
  rw [← q_pow_d_typeA_one] at hK
  have hP : (∏ l ∈ Finset.range m,
      ((((q k (halfParameter k) ^ 2) ^ ((m : ℤ) - l) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun l hl => ?_
    have hl' := Finset.mem_range.1 hl
    rw [← zpow_natCast, ← zpow_mul]
    exact q_zpow_sub_one_ne_zero (constantCoeff_halfParameter_ne_zero k) (by push_cast; omega)
  by_cases hi : 0 ≤ i ∧ i ≤ n
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
    have hj : j ≤ n := Int.ofNat_le.1 hi.2
    have hGval : G = ((q k (halfParameter k) ^ ((m : ℤ) * j) : (k⟦X⟧)ˣ) : k⟦X⟧) *
        qBinomial (q k (halfParameter k)) (j + m) m := by
      have h1 := prod_mul_qBinomial (q k (halfParameter k)) (j + m) m
      have h2 : ∏ l ∈ Finset.range m,
          ((((q k (halfParameter k) ^ 2) ^ (((j + m : ℕ) : ℤ) - l) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1) =
          ∏ l ∈ Finset.range m,
            ((((q k (halfParameter k) ^ 2) ^ ((j : ℤ) + m - l) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1) := by
        rw [Nat.cast_add]
      rw [h2, ← hG] at h1
      rw [← mul_left_cancel₀ hP h1]
      congr 1
      exact val_zpow_congr _ (by push_cast; ring)
    have hc : (((q k (halfParameter k) ^ 2) ^ (-((m : ℤ) * j)) : (k⟦X⟧)ˣ) : k⟦X⟧) * G =
        ((q k (halfParameter k) ^ (-((m : ℤ) * j)) : (k⟦X⟧)ˣ) : k⟦X⟧) *
          qBinomial (q k (halfParameter k)) (m + j) m := by
      rw [hGval, add_comm j m, ← mul_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_mul, ← Units.val_mul, ← zpow_add]
      exact val_zpow_congr _ (by push_cast; ring)
    have h := map_twistedDividedPower_apply_twistedDividedPower (ρ := ρ) (i := (0 : Fin 1)) m j v₀
    rw [q_pow_d_typeA_one] at h
    rw [weightBasis_natCast k ρ n v₀ hv hj, hc]
    by_cases hjm : j + m ≤ n
    · have e1 : ((j : ℕ) : ℤ) + m = ((m + j : ℕ) : ℤ) := by push_cast; ring
      rw [e1, weightBasis_natCast k ρ n v₀ hv (by omega)]
      exact h
    · rw [weightBasis_of_gt k ρ n v₀ hv (by omega), smul_zero]
      have h0 := map_twistedDividedPower_apply_eq_zero (j := m + j) hK hF (by omega)
      rw [q_pow_d_typeA_one] at h0
      refine h.trans ?_
      rw [h0, smul_zero]
  · rw [weightBasis, if_neg hi, map_zero]
    by_cases h2 : (n : ℤ) < i + m ∨ i + m < 0
    · rcases h2 with h2 | h2
      · rw [weightBasis_of_gt k ρ n v₀ hv h2, smul_zero]
      · rw [weightBasis_of_neg k ρ n v₀ hv h2, smul_zero]
    · have h4 : ∏ l ∈ Finset.range m,
          ((((q k (halfParameter k) ^ 2) ^ (i + m - l) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1) = 0 := by
        refine Finset.prod_eq_zero (i := (i + m).toNat) (Finset.mem_range.2 (by omega)) ?_
        rw [show i + m - ((i + m).toNat : ℕ) = 0 by omega, zpow_zero, Units.val_one, sub_self]
      rw [h4] at hG
      rw [(mul_eq_zero.1 hG).resolve_left hP, mul_zero, zero_smul]

end Formulas

section Model

variable (k : Type*) [Field k] [CharZero k] (n : ℕ)

/-- **The source's case.**  In the representation of rank `n + 1` by matrices the first basis
vector `e_0` is a highest weight vector: the module is free of rank `n + 1`, `E e_0 = 0`,
`H e_0 = n e_0`, and `e_0` generates the module. -/
theorem isHighestWeightVector_stdVec_zero (ht : constantCoeff (halfParameter k) ≠ 0) :
    IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
      (stdVec k n 0) := by
  obtain ⟨h1, h2, -, h4⟩ := stdVec_zero_highestWeight k n ht
  exact ⟨inferInstance, Module.finrank_fin_fun _, h1, h2, h4⟩

variable {k n} in
/-- **The weight basis of `V_n`.**  For the highest weight vector `e_0` of the representation of
rank `n + 1`, `v_j = v^(nj - j(j-1)/2) e_j` for `0 ≤ j ≤ n`. -/
theorem weightBasis_std (ht : constantCoeff (halfParameter k) ≠ 0)
    (hv : IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
      (stdVec k n 0)) {j : ℕ} (hj : j ≤ n) :
    weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n (stdVec k n 0) hv j =
      ((q k (halfParameter k) ^ ((n : ℤ) * j - (j * (j - 1) / 2 : ℕ)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        stdVec k n j := by
  have hK := stdEnd_K_pow_stdVec (n := n) (CartanDatum.typeA 1) ht 0 0 j
  have hF := stdEnd_dividedPower_F_stdVec_zero (n := n) (CartanDatum.typeA 1) ht 0 j
  rw [q_pow_d_typeA_one] at hK hF
  rw [weightBasis_natCast k _ n _ hv hj, tildeF, map_smul, LinearMap.smul_apply, map_mul,
    Module.End.mul_apply, hK, map_smul, hF, smul_smul]
  congr 1
  rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← Units.val_mul, ← zpow_add]
  exact val_zpow_congr _ (by push_cast; ring)

/-- **The weight basis of the source's module.**  The first basis vector `e_0` of the
representation of rank `n + 1` by matrices is a highest weight vector of weight `n`, and the
weight basis attached to it is `v_j = v^(nj - j(j-1)/2) e_j`, `0 ≤ j ≤ n`. -/
theorem exists_weightBasis_std (ht : constantCoeff (halfParameter k) ≠ 0) :
    ∃ hv : IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
        (stdVec k n 0),
      ∀ j : ℕ, j ≤ n →
        weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n (stdVec k n 0)
            hv j =
          ((q k (halfParameter k) ^ ((n : ℤ) * j - (j * (j - 1) / 2 : ℕ)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
            stdVec k n j :=
  ⟨isHighestWeightVector_stdVec_zero k n ht, fun _ hj => weightBasis_std ht _ hj⟩

variable {k n} in
/-- In `V_n` the vectors `v_0, …, v_n` are a basis. -/
theorem exists_basis_weightBasis_std (ht : constantCoeff (halfParameter k) ≠ 0)
    (hv : IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
      (stdVec k n 0)) :
    ∃ b : Module.Basis (Fin (n + 1)) k⟦X⟧ (Fin (n + 1) → k⟦X⟧), ∀ a : Fin (n + 1),
      b a = weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
        (stdVec k n 0) hv ((a : ℕ) : ℤ) := by
  refine ⟨(Pi.basisFun k⟦X⟧ (Fin (n + 1))).unitsSMul fun a =>
    q k (halfParameter k) ^ ((n : ℤ) * (a : ℕ) - (((a : ℕ) * ((a : ℕ) - 1) / 2 : ℕ) : ℤ)),
    fun a => ?_⟩
  rw [Module.Basis.unitsSMul_apply, Pi.basisFun_apply,
    weightBasis_std ht hv (Nat.lt_succ_iff.1 a.isLt), stdVec_of_lt a.isLt]
  rfl

variable {k n} in
/-- **Every module with a highest weight vector of weight `n` is `V_n`.**  It is isomorphic, as a
representation of `U_h(sl₂)`, to the representation of rank `n + 1` by matrices, and the
isomorphism carries `v_j` to `v^(nj - j(j-1)/2) e_j` for `0 ≤ j ≤ n`. -/
theorem exists_linearEquiv_std {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    (ρ : UhB k (CartanDatum.typeA 1) (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ V) (v₀ : V)
    (hv : IsHighestWeightVector k ρ n v₀) (ht : constantCoeff (halfParameter k) ≠ 0) :
    ∃ e : V ≃ₗ[k⟦X⟧] (Fin (n + 1) → k⟦X⟧),
      (∀ (x : UhB k (CartanDatum.typeA 1) (halfParameter k)) (v : V),
          e (ρ x v) = stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht x (e v)) ∧
        ∀ j : ℕ, j ≤ n → e (weightBasis k ρ n v₀ hv j) =
          ((q k (halfParameter k) ^ ((n : ℤ) * j - (j * (j - 1) / 2 : ℕ)) : (k⟦X⟧)ˣ) : k⟦X⟧) •
            stdVec k n j := by
  obtain ⟨e, he, hb⟩ := exists_linearEquiv_weightBasis k ρ n v₀ hv _ _
    (isHighestWeightVector_stdVec_zero k n ht)
  exact ⟨e, he, fun j hj => by
    rw [hb, weightBasis_std ht (isHighestWeightVector_stdVec_zero k n ht) hj]⟩

/-- In `V_1`: `v_1 = v e_1`. -/
theorem weightBasis_std_one_one (k : Type*) [Field k] [CharZero k]
    (ht : constantCoeff (halfParameter k) ≠ 0)
    (hv : IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht) 1
      (stdVec k 1 0)) :
    weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht) 1 (stdVec k 1 0) hv 1 =
      ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) • stdVec k 1 1 := by
  have h := weightBasis_std ht hv (le_refl 1)
  simpa using h

/-- In `V_2`: `v_2 = v³ e_2`. -/
theorem weightBasis_std_two_two (k : Type*) [Field k] [CharZero k]
    (ht : constantCoeff (halfParameter k) ≠ 0)
    (hv : IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 2 ht) 2
      (stdVec k 2 0)) :
    weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 2 ht) 2 (stdVec k 2 0) hv 2 =
      ((q k (halfParameter k) ^ 3 : (k⟦X⟧)ˣ) : k⟦X⟧) • stdVec k 2 2 := by
  have h := weightBasis_std ht hv (le_refl 2)
  have e : ((2 : ℕ) : ℤ) * ((2 : ℕ) : ℤ) - ((2 * (2 - 1) / 2 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) := by
    norm_num
  rw [e, zpow_natCast] at h
  exact_mod_cast h

variable {k n} in
/-- The first formula of the source in `V_n`: `K v_i = v^(n-2i) v_i` for every integer `i`. -/
theorem map_K_apply_weightBasis_std (ht : constantCoeff (halfParameter k) ≠ 0)
    (hv : IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
      (stdVec k n 0)) (i : ℤ) :
    stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht
        (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k))
        (weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
          (stdVec k n 0) hv i) =
      ((q k (halfParameter k) ^ ((n : ℤ) - 2 * i) : (k⟦X⟧)ˣ) : k⟦X⟧) •
        weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
          (stdVec k n 0) hv i :=
  (map_K_apply_weightBasis k _ n _ hv i).1

variable {k n} in
/-- The second formula of the source in `V_n`, for `m = 1`: `e v_i = (q^(n-i+1) - 1) v_(i-1)`
for every integer `i`, where `e = (v - v⁻¹) E` and `q = v²`. -/
theorem map_e_apply_weightBasis_std (ht : constantCoeff (halfParameter k) ≠ 0)
    (hv : IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
      (stdVec k n 0)) (i : ℤ) :
    stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht
        ((((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧) -
            (((q k (halfParameter k))⁻¹ : (k⟦X⟧)ˣ) : k⟦X⟧)) •
          E k (CartanDatum.typeA 1) (halfParameter k) 0)
        (weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
          (stdVec k n 0) hv i) =
      ((((q k (halfParameter k) ^ 2) ^ ((n : ℤ) - i + 1) : (k⟦X⟧)ˣ) : k⟦X⟧) - 1) •
        weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) n
          (stdVec k n 0) hv (i - 1) := by
  have h := map_e_pow_apply_weightBasis k _ n _ hv 1 i
  simpa using h

omit [CharZero k] in
/-- The first two basis vectors of `V_1` are `(1, 0)` and `(0, 1)`. -/
theorem stdVec_one_eq : stdVec k 1 0 = ![1, 0] ∧ stdVec k 1 1 = ![0, 1] := by
  constructor <;> funext a <;> fin_cases a <;> simp [stdVec]

/-- **The example of the source.**  In `V_1` the vector `v₀ = (1, 0)` is a highest weight
vector, and its weight basis is `(1, 0)`, `(0, v)`. -/
theorem weightBasis_std_one (ht : constantCoeff (halfParameter k) ≠ 0) :
    ∃ hv : IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht) 1
        ![1, 0],
      weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht) 1 ![1, 0] hv 0 =
        ![1, 0] ∧
      weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht) 1 ![1, 0] hv 1 =
        ![0, ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧)] := by
  have hv0 := isHighestWeightVector_stdVec_zero k 1 ht
  have hv : IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht) 1
      ![1, 0] := by
    rw [← (stdVec_one_eq k).1]
    exact hv0
  refine ⟨hv, weightBasis_zero k _ 1 _ hv, ?_⟩
  rw [← weightBasis_congr k _ 1 (stdVec_one_eq k).1 hv0 hv, weightBasis_std_one_one k ht hv0,
    (stdVec_one_eq k).2]
  funext a
  fin_cases a <;> simp

/-- **The example of the source, with nothing assumed.**  Over a field of characteristic zero
the hypothesis `ht` of the tests of this section holds, the constant coefficient of the
parameter being `1/2`: the representation `V_1` by matrices exists, `(1, 0)` is a highest weight
vector of it, and its weight basis is `(1, 0)`, `(0, v)`. -/
theorem exists_weightBasis_std_one :
    ∃ (ht : constantCoeff (halfParameter k) ≠ 0)
      (hv : IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht) 1
        ![1, 0]),
      weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht) 1 ![1, 0] hv 0 =
        ![1, 0] ∧
      weightBasis k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht) 1 ![1, 0] hv 1 =
        ![0, ((q k (halfParameter k) : (k⟦X⟧)ˣ) : k⟦X⟧)] :=
  ⟨constantCoeff_halfParameter_ne_zero k,
    weightBasis_std_one k (constantCoeff_halfParameter_ne_zero k)⟩

/-- **A vector that is not of highest weight.**  The second basis vector `(0, 1)` of `V_1` has
`E (0, 1) = (1, 0)`, not `0`: it is not a highest weight vector. -/
theorem not_isHighestWeightVector_stdVec_one_one (ht : constantCoeff (halfParameter k) ≠ 0) :
    stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht
          (E k (CartanDatum.typeA 1) (halfParameter k) 0) (stdVec k 1 1) = stdVec k 1 0 ∧
      ¬ IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht) 1
        (stdVec k 1 1) := by
  have h1 : stdEnd k (CartanDatum.typeA 1) (halfParameter k) 1 ht
      (E k (CartanDatum.typeA 1) (halfParameter k) 0) (stdVec k 1 1) = stdVec k 1 0 := by
    have h2 := stdEnd_E_stdVec_succ (n := 1) (CartanDatum.typeA 1) ht 0 0
    simpa using h2
  refine ⟨h1, fun h => ?_⟩
  have h3 := h.2.2.1
  rw [h1] at h3
  have h4 := congrFun h3 ⟨0, by norm_num⟩
  rw [stdVec_apply_self] at h4
  exact one_ne_zero h4

/-- **The weight is part of the condition.**  The first basis vector of `V_n` is not a highest
weight vector for a weight `m ≠ n`: the rank of the module is `n + 1`, not `m + 1`. -/
theorem not_isHighestWeightVector_stdVec_zero_of_ne (ht : constantCoeff (halfParameter k) ≠ 0)
    {m : ℕ} (hm : m ≠ n) :
    ¬ IsHighestWeightVector k (stdEnd k (CartanDatum.typeA 1) (halfParameter k) n ht) m
      (stdVec k n 0) := by
  intro h
  have h1 := h.2.1
  rw [Module.finrank_fin_fun] at h1
  exact hm (by omega)

end Model

end UhB

end QuantumGroup
