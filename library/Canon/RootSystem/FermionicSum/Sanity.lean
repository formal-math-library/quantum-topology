/-
Tests for the fermionic sums.
-/
import Canon.RootSystem.FermionicSum
import Canon.Lemmas.RootSystem.DegreeFamily
import Canon.Lemmas.QuantumGroup.SmallModules
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Tests for `CartanDatum.fermionicSum`

For `sl(2)` and one factor `W_m` the sum is `1` at the top weight and `0` below it; for two
factors `W_1` it is `1` at both weights `2` and `0`, and `-1` at the weight `-2`, where a vacancy
number is negative; weights outside the cone give `0`. For `B₂` the trivial weight of two spinor
factors has the sum `1`, the multiplicity of the trivial module.
-/

namespace QuantumGroup

namespace FermionicSumSanity

open CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- Value. The binomial: `binom (p + 0, 0) = 1`, `binom (p + 1, 1) = p + 1`,
`binom (p + 2, 2) = (p + 1) (p + 2) / 2`. -/
theorem polyBinomial_values (p : ℚ) :
    polyBinomial p 0 = 1 ∧ polyBinomial p 1 = p + 1 ∧ polyBinomial p 2 = (p + 1) * (p + 2) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [polyBinomial]
  · simp [polyBinomial]
  · simp [polyBinomial, Finset.prod_range_succ]
    exact Or.inl (by ring)

/-- Property. The binomial vanishes for `-n ≤ p ≤ -1` and can be negative below. -/
theorem polyBinomial_negative :
    (∀ n t : ℕ, t < n → polyBinomial (-(t : ℚ) - 1) n = 0) ∧ polyBinomial (-3) 1 = -2 := by
  refine ⟨fun n t ht => ?_, by simp [polyBinomial]; norm_num⟩
  rw [polyBinomial, Finset.prod_eq_zero (Finset.mem_range.2 ht) (by ring), zero_div]

omit [Fintype I] in
/-- Property. If the sum of a family is zero the family is zero. -/
theorem totalDegree_eq_zero {N : (I × ℕ+) →₀ ℕ} (h : totalDegree N = 0) : N = 0 := by
  ext p
  by_contra hp
  have h1 := congrFun h p.1
  rw [totalDegree, Finsupp.sum] at h1
  have hpos : ∀ u ∈ N.support, (0 : ℤ) ≤ if u.1 = p.1 then ((u.2 : ℕ) : ℤ) * N u else 0 :=
    fun u _ => by split <;> positivity
  have := (Finset.sum_eq_zero_iff_of_nonneg hpos).1 h1 p (Finsupp.mem_support_iff.2 hp)
  simp at this
  exact hp this

omit [Fintype I] in
/-- The degree of a family with one entry. -/
theorem totalDegree_single (p : I × ℕ+) (n : ℕ) (i : I) :
    totalDegree (Finsupp.single p n) i = if p.1 = i then ((p.2 : ℕ) : ℤ) * n else 0 := by
  rw [totalDegree, Finsupp.sum_single_index]
  simp

section slTwo

variable (D : CartanDatum (Fin 1))

/-- The weight of an element of the root lattice of `sl(2)`. -/
theorem toWeight_one (β : Fin 1 → ℤ) (j : Fin 1) : D.toWeight β j = 2 * β 0 := by
  rw [Fin.eq_zero j]
  simp [CartanDatum.toWeight, CartanDatum.simpleRoot, D.cartan_diag, mul_comm]

/-- The families of degree one. -/
theorem totalDegree_eq_one {N : (Fin 1 × ℕ+) →₀ ℕ} (h : totalDegree N 0 = 1) :
    N = Finsupp.single (0, 1) 1 := by
  rw [totalDegree, Finsupp.sum] at h
  have key : ∀ p ∈ N.support, ((p.2 : ℕ) : ℤ) * N p ≤ 1 := fun p hp => by
    rw [← h]
    refine le_trans ?_ (Finset.single_le_sum (f := fun u =>
      if u.1 = 0 then ((u.2 : ℕ) : ℤ) * N u else 0) (fun u _ => by split <;> positivity) hp)
    simp [Fin.eq_zero p.1]
  have h1 : ∀ p ∈ N.support, p = ((0 : Fin 1), (1 : ℕ+)) := fun p hp => by
    have hk : (1 : ℤ) ≤ ((p.2 : ℕ) : ℤ) := by exact_mod_cast p.2.2
    have hn : (1 : ℤ) ≤ N p := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hp)
    refine Prod.ext (Fin.eq_zero _) (PNat.coe_inj.1 ?_)
    have := key p hp
    have : ((p.2 : ℕ) : ℤ) ≤ 1 := by nlinarith
    have h2 : (p.2 : ℕ) ≤ 1 := by exact_mod_cast this
    have h3 := p.2.2
    simp only [PNat.one_coe]
    omega
  have hsub : N.support ⊆ {((0 : Fin 1), (1 : ℕ+))} := fun p hp => Finset.mem_singleton.2 (h1 p hp)
  obtain ⟨n, rfl⟩ : ∃ n, N = Finsupp.single ((0 : Fin 1), (1 : ℕ+)) n :=
    ⟨_, (Finsupp.support_subset_singleton.1 hsub)⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp at h
  · rw [Finsupp.support_single _ hn] at h
    simp at h
    rw [h]

/-- Value. One factor `W_m` of `sl(2)`, at its top weight `m`: the sum is `1`. -/
theorem fermionicSum_top (m : ℕ+) :
    D.fermionicSum (Finsupp.single ((0 : Fin 1), m) 1) (fun _ => ((m : ℕ) : ℤ)) = 1 := by
  have hset : {N : (Fin 1 × ℕ+) →₀ ℕ | D.toWeight (totalDegree N) =
      totalDegree (Finsupp.single ((0 : Fin 1), m) 1) - fun _ => ((m : ℕ) : ℤ)} = {0} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one,
      toWeight_one, Pi.sub_apply]
    constructor
    · intro h
      simp [totalDegree] at h
      exact totalDegree_eq_zero (funext fun j => by rw [Fin.eq_zero j]; simpa [totalDegree] using h)
    · rintro rfl
      simp [totalDegree]
  rw [CartanDatum.fermionicSum, hset, finsum_mem_singleton]
  simp

/-- Value. One factor `W_1` of `sl(2)` at the weight `-1`: the vacancy is `-1` and the sum `0`. -/
theorem fermionicSum_below (hd : D.d 0 = 1) :
    D.fermionicSum (Finsupp.single ((0 : Fin 1), (1 : ℕ+)) 1) (fun _ => -1) = 0 := by
  have hset : {N : (Fin 1 × ℕ+) →₀ ℕ | D.toWeight (totalDegree N) =
      totalDegree (Finsupp.single ((0 : Fin 1), (1 : ℕ+)) 1) - fun _ => (-1 : ℤ)} =
        {Finsupp.single (0, 1) 1} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one,
      toWeight_one, Pi.sub_apply]
    constructor
    · intro h
      simp [totalDegree] at h
      have : totalDegree N 0 = 1 := by simp [totalDegree]; linarith
      exact totalDegree_eq_one this
    · intro h
      subst h
      simp [totalDegree]
  rw [CartanDatum.fermionicSum, hset, finsum_mem_singleton]
  simp [vacancy, polyBinomial, hd, D.cartan_diag]
  norm_num

/-- Value. Two factors `W_1` of `sl(2)` at the weight `0`: one family, with vacancy `0`. -/
theorem fermionicSum_two (hd : D.d 0 = 1) :
    D.fermionicSum (Finsupp.single ((0 : Fin 1), (1 : ℕ+)) 2) (fun _ => 0) = 1 := by
  have hset : {N : (Fin 1 × ℕ+) →₀ ℕ | D.toWeight (totalDegree N) =
      totalDegree (Finsupp.single ((0 : Fin 1), (1 : ℕ+)) 2) - fun _ => (0 : ℤ)} =
        {Finsupp.single (0, 1) 1} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one,
      toWeight_one, Pi.sub_apply]
    constructor
    · intro h
      simp [totalDegree] at h
      have : totalDegree N 0 = 1 := by simp [totalDegree]; linarith
      exact totalDegree_eq_one this
    · intro h
      subst h
      simp [totalDegree]
  rw [CartanDatum.fermionicSum, hset, finsum_mem_singleton]
  simp [vacancy, polyBinomial, hd, D.cartan_diag]

/-- Non-example. A weight of the wrong parity gives `0`. -/
theorem fermionicSum_parity :
    D.fermionicSum (Finsupp.single ((0 : Fin 1), (1 : ℕ+)) 1) (fun _ => 0) = 0 := by
  refine finsum_mem_eq_zero_of_forall_eq_zero fun N hN => ?_
  have h := congrFun hN 0
  simp [toWeight_one, totalDegree] at h
  omega

/-- Value. Two factors `W_1` of `sl(2)` at the weight `-2`, whatever the symmetrizer: two families
with negative vacancy, of values `0` and `-1`. -/
theorem fermionicSum_two_below :
    D.fermionicSum (Finsupp.single ((0 : Fin 1), (1 : ℕ+)) 2) (fun _ => -2) = -1 := by
  have hset : {N : (Fin 1 × ℕ+) →₀ ℕ | D.toWeight (totalDegree N) =
      totalDegree (Finsupp.single ((0 : Fin 1), (1 : ℕ+)) 2) - fun _ => (-2 : ℤ)} =
        {Finsupp.single (0, 1) 2, Finsupp.single (0, 2) 1} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← degree_eq_two_iff, funext_iff, Fin.forall_fin_one]
    simp only [toWeight_one, Pi.sub_apply, totalDegree_single]
    simp [totalDegree]
    omega
  have hne : Finsupp.single ((0 : Fin 1), (1 : ℕ+)) 2 ≠ Finsupp.single (0, 2) 1 := fun h => by
    simpa using DFunLike.congr_fun h (0, 1)
  rw [CartanDatum.fermionicSum, hset, finsum_mem_pair hne]
  have hd : (D.d 0 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos 0).ne'
  simp [vacancy, polyBinomial, D.cartan_diag, Finset.prod_range_succ]
  field_simp
  norm_num

end slTwo

/-- Value. Two spinor factors of `B₂` at the weight `0`: the families are `(α₁ | 2α₂)` with the
vacancies `0, 0` and `(α₁ | α₂, α₂)` with the vacancies `0, -1`, of values `1` and `0`. -/
theorem fermionicSum_typeB2 (D : CartanDatum (Fin 2)) (h01 : D.cartan 0 1 = -1)
    (h10 : D.cartan 1 0 = -2) (hd0 : D.d 0 = 2) (hd1 : D.d 1 = 1) :
    D.fermionicSum (Finsupp.single ((1 : Fin 2), (1 : ℕ+)) 2) 0 = 1 := by
  have hset : {N : (Fin 2 × ℕ+) →₀ ℕ | D.toWeight (totalDegree N) =
      totalDegree (Finsupp.single ((1 : Fin 2), (1 : ℕ+)) 2) - 0} =
        {Finsupp.single (0, 1) 1 + Finsupp.single (1, 2) 1,
          Finsupp.single (0, 1) 1 + Finsupp.single (1, 1) 2} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [← degree_eq_one_two_iff, funext_iff, Fin.forall_fin_two]
    change _ ↔ totalDegree N 0 = 1 ∧ totalDegree N 1 = 2
    simp [toWeight, simpleRoot, Fin.sum_univ_two, D.cartan_diag, h01, h10, totalDegree_single]
    omega
  have hne : Finsupp.single ((0 : Fin 2), (1 : ℕ+)) 1 + Finsupp.single (1, 2) 1 ≠
      Finsupp.single (0, 1) 1 + Finsupp.single (1, 1) 2 := fun h => by
    simpa using DFunLike.congr_fun h (1, 1)
  rw [CartanDatum.fermionicSum, hset, finsum_mem_pair hne]
  have s₁ : (Finsupp.single ((0 : Fin 2), (1 : ℕ+)) 1 + Finsupp.single (1, 2) 1).support =
      {(0, 1), (1, 2)} := by
    rw [Finsupp.support_add_eq (by simp [Finsupp.support_single])]
    simp [Finsupp.support_single]
  have s₂ : (Finsupp.single ((0 : Fin 2), (1 : ℕ+)) 1 + Finsupp.single (1, 1) 2).support =
      {(0, 1), (1, 1)} := by
    rw [Finsupp.support_add_eq (by simp [Finsupp.support_single])]
    simp [Finsupp.support_single]
  rw [s₁, s₂, Finset.prod_pair (by simp), Finset.prod_pair (by simp)]
  have hv : ∀ (a b : (Fin 2 × ℕ+) →₀ ℕ) (f : Fin 2 × ℕ+ → ℚ),
      ((a + b).sum fun p n => (n : ℚ) * f p) =
        (a.sum fun p n => (n : ℚ) * f p) + b.sum fun p n => (n : ℚ) * f p := fun a b f =>
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring
  simp only [vacancy, mul_assoc, hv, Finsupp.sum_single_index, Nat.cast_zero, zero_mul]
  norm_num [polyBinomial, D.cartan_diag, h01, h10, hd0, hd1, Finset.prod_range_succ]

end FermionicSumSanity

end QuantumGroup
