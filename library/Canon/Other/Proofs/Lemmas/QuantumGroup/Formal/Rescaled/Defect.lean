import Canon.Other.Proofs.Algebra.AdicSum
import Canon.Other.Proofs.Lemmas.Algebra.SubsetDefect
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.IteratedComultiplication
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.PBW

/-!
# The lattice of elements with divisible defects

The defect `δ_S x` of `x` in `U_ℏ` at a set `S` of legs is the alternating sum over `T ⊆ S` of its
iterated comultiplications into `T`. The elements with `δ_S x` divisible by `ℏ ^ |S|` for all `S`
form a subalgebra, closed under adic limits, which contains `ℏ E_i`, `ℏ F_i`, `ℏ H_i` and the
exponentials of the `H_i`.

## Main definitions

* `Canon.FormalQuantumGroup.IsStandardData.defect`: the defects.
* `Canon.FormalQuantumGroup.IsStandardData.defectLattice`: the lattice.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.defect_mul`: the defects of a product.
* `Canon.FormalQuantumGroup.IsStandardData.defectLattice_mul_mem`: closure under products.
-/

open scoped TensorProduct
open PowerSeries Finset

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}
  {w : List I} {n : ℕ}

/-- The defect at `S`: the alternating sum of the iterated comultiplications into subsets. -/
def defect (h : IsStandardData D d w) (S : Finset (Fin n)) :
    FormalQuantumGroup D.a d →ₗ[PowerSeries k] TensorPower D.a d n :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S \ T).card • (h.legsComul T).toLinearMap

theorem defect_apply (h : IsStandardData D d w) (S : Finset (Fin n))
    (x : FormalQuantumGroup D.a d) :
    h.defect S x = subsetDefect (fun T ↦ h.legsComul T x) S := by
  simp [defect, subsetDefect]

/-- The elements of `U_ℏ` whose defect at every set `S` of legs is divisible by `ℏ ^ |S|`. -/
def defectLattice (h : IsStandardData D d w) :
    Submodule (PowerSeries k) (FormalQuantumGroup D.a d) :=
  ⨅ (n : ℕ) (S : Finset (Fin n)),
    (LinearMap.range (LinearMap.lsmul (PowerSeries k) (TensorPower D.a d n)
      ((X : PowerSeries k) ^ S.card))).comap (h.defect S)

theorem mem_defectLattice_iff {h : IsStandardData D d w} {x : FormalQuantumGroup D.a d} :
    x ∈ h.defectLattice ↔ ∀ (n : ℕ) (S : Finset (Fin n)),
      ∃ y, h.defect S x = (X : PowerSeries k) ^ S.card • y := by
  simp [defectLattice, LinearMap.mem_range, eq_comm]

variable (h : IsStandardData D d w)

/-- The defects of scalars are zero at non-empty sets. -/
theorem defect_algebraMap (S : Finset (Fin n)) (r : PowerSeries k) :
    h.defect S (algebraMap _ _ r) = if S = ∅ then algebraMap _ _ r else 0 := by
  simp only [defect_apply, AlgHom.commutes, subsetDefect_const]

/-- The defects of a product. -/
theorem defect_mul (S : Finset (Fin n)) (x y : FormalQuantumGroup D.a d) :
    h.defect S (x * y) = ∑ p ∈ (S.powerset ×ˢ S.powerset).filter (fun p ↦ p.1 ∪ p.2 = S),
      h.defect p.1 x * h.defect p.2 y := by
  simp only [defect_apply, map_mul]
  exact subsetDefect_mul _ _ _

/-- The defects at disjoint sets commute. -/
theorem commute_defect {A B : Finset (Fin n)} (hAB : Disjoint A B)
    (x y : FormalQuantumGroup D.a d) : Commute (h.defect A x) (h.defect B y) := by
  rw [defect_apply, defect_apply, subsetDefect, subsetDefect]
  exact Commute.sum_left _ _ _ fun T hT ↦ Commute.sum_right _ _ _ fun S hS ↦
    ((h.commute_legsComul (disjoint_of_subset_left (mem_powerset.1 hT)
      (disjoint_of_subset_right (mem_powerset.1 hS) hAB)) x y).smul_left _).smul_right _

/-- Scalars are in the lattice. -/
theorem algebraMap_mem_defectLattice (r : PowerSeries k) :
    algebraMap _ _ r ∈ h.defectLattice :=
  mem_defectLattice_iff.2 fun n S ↦ by
    rw [defect_algebraMap]
    split_ifs with hS
    exacts [⟨algebraMap _ _ r, by simp [hS]⟩, ⟨0, by simp⟩]

theorem one_mem_defectLattice : (1 : FormalQuantumGroup D.a d) ∈ h.defectLattice := by
  simpa using h.algebraMap_mem_defectLattice 1

/-- The lattice is closed under products. -/
theorem defectLattice_mul_mem {x y : FormalQuantumGroup D.a d} (hx : x ∈ h.defectLattice)
    (hy : y ∈ h.defectLattice) : x * y ∈ h.defectLattice := by
  refine mem_defectLattice_iff.2 fun n S ↦ ?_
  choose u hu using fun A : Finset (Fin n) ↦ mem_defectLattice_iff.1 hx n A
  choose v hv using fun A : Finset (Fin n) ↦ mem_defectLattice_iff.1 hy n A
  rw [defect_mul]
  refine ⟨∑ p ∈ (S.powerset ×ˢ S.powerset).filter (fun p ↦ p.1 ∪ p.2 = S),
    (X : PowerSeries k) ^ (p.1.card + p.2.card - S.card) • (u p.1 * v p.2), ?_⟩
  rw [smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [hu, hv, smul_mul_smul_comm, ← pow_add, smul_smul, ← pow_add]
  congr 2
  have := card_union_le p.1 p.2
  rw [(mem_filter.1 hp).2] at this
  omega

/-- The lattice is closed in the adic topology. -/
theorem mem_defectLattice_of_forall_sub {x : FormalQuantumGroup D.a d}
    (hx : ∀ N : ℕ, ∃ y ∈ h.defectLattice, ∃ z, x - y = (X : PowerSeries k) ^ N • z) :
    x ∈ h.defectLattice := by
  refine mem_defectLattice_iff.2 fun n S ↦ ?_
  obtain ⟨y, hy, z, hz⟩ := hx S.card
  obtain ⟨u, hu⟩ := mem_defectLattice_iff.1 hy n S
  exact ⟨u + h.defect S z, by
    rw [smul_add, ← hu, ← map_smul, ← hz, map_sub]; abel⟩

/-- An element whose defects are divisible by `ℏ ^ (|S| - 1)` gives one of the lattice times
`ℏ`. -/
theorem X_smul_mem_defectLattice {x : FormalQuantumGroup D.a d}
    (hx : ∀ (n : ℕ) (S : Finset (Fin n)),
      ∃ y, h.defect S x = (X : PowerSeries k) ^ (S.card - 1) • y) :
    (X : PowerSeries k) • x ∈ h.defectLattice := by
  refine mem_defectLattice_iff.2 fun n S ↦ ?_
  obtain ⟨y, hy⟩ := hx n S
  refine ⟨(X : PowerSeries k) ^ (S.card - 1 + 1 - S.card) • y, ?_⟩
  rw [map_smul, hy, smul_smul, smul_smul, ← pow_succ', ← pow_add]
  congr 2
  omega

/-! ### Exponentials -/

/-- `exp (ℏ y) - 1` is divisible by `ℏ`. -/
theorem tensorMk_expSeries_sub_one (y : ⨂[k] _ : Fin n, Free I k) :
    tensorMk D.a d (expSeries (k := k) y) - 1 =
      (X : PowerSeries k) • tensorMk D.a d (divX (expSeries (k := k) y)) := by
  rw [smul_tensorMk, ← map_one (tensorMk D.a d), ← map_sub]
  congr 1
  ext (_ | N) <;> simp [scalarSeries, divX, expSeries, coeff_succ_X_mul, coeff_zero_X_mul]

/-- The exponential of an element with additive comultiplications. -/
theorem legsComul_mk_expSeries {y : Free I k}
    (hy : ∀ T : Finset (Fin n), legsComulSymbol d T y = C (∑ l ∈ T, inLeg l y))
    (T : Finset (Fin n)) :
    h.legsComul T (FormalQuantumGroup.mk D.a d (expSeries (k := k) y)) =
      tensorMk D.a d (expSeries (k := k) (∑ l ∈ T, inLeg l y)) := by
  rw [legsComul_mk, extend_expSeries_of_apply _ (hy T)]

/-- The defects of the exponential of an element with additive comultiplications are divisible. -/
theorem exists_defect_expSeries {y : Free I k}
    (hy : ∀ T : Finset (Fin n), legsComulSymbol d T y = C (∑ l ∈ T, inLeg l y))
    (S : Finset (Fin n)) :
    ∃ z, h.defect S (FormalQuantumGroup.mk D.a d (expSeries (k := k) y)) =
      (X : PowerSeries k) ^ S.card • z := by
  induction S using Finset.induction with
  | empty => exact ⟨_, by rw [card_empty, pow_zero, one_smul]⟩
  | insert a S ha ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨tensorMk D.a d (divX (expSeries (k := k) (inLeg a y))) * z, ?_⟩
    rw [defect_apply, subsetDefect_insert _ ha,
      subsetDefect_congr (g' := fun T ↦ (tensorMk D.a d (expSeries (k := k) (inLeg a y)) - 1) *
        h.legsComul T (FormalQuantumGroup.mk D.a d (expSeries (k := k) y))) fun T hT ↦ ?_,
      subsetDefect_const_mul, ← defect_apply, hz, tensorMk_expSeries_sub_one, smul_mul_smul_comm,
      card_insert_of_notMem ha, pow_succ']
    have haT : a ∉ T := fun e ↦ ha (hT e)
    rw [sub_mul, one_mul, legsComul_mk_expSeries h hy, legsComul_mk_expSeries h hy,
      sum_insert haT, expSeries_add_of_commute, map_mul]
    exact commute_of_mem_legsAlgebra (disjoint_singleton_left.2 haT)
      (inLeg_mem_legsAlgebra (mem_singleton_self a) y)
      (sum_mem fun l hl ↦ inLeg_mem_legsAlgebra hl y)

/-- A combination of the symbols `H i` has additive comultiplications. -/
theorem legsComulSymbol_sum_freeH {ι : Type*} (s : Finset ι) (c : ι → k) (f : ι → I)
    (T : Finset (Fin n)) :
    legsComulSymbol d T (∑ i ∈ s, c i • freeH (f i)) =
      C (∑ l ∈ T, inLeg l (∑ i ∈ s, c i • freeH (f i))) := by
  simp only [map_sum, map_smul, legsComulSymbol_freeH, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun i _ ↦
    (map_smul (constSeries k (⨂[k] _ : Fin n, Free I k)) (c i) _).symm

/-- The exponentials of combinations of the `H i` are in the lattice. -/
theorem mk_expSeries_mem_defectLattice {ι : Type*} (s : Finset ι) (c : ι → k) (f : ι → I) :
    FormalQuantumGroup.mk D.a d (expSeries (k := k) (∑ i ∈ s, c i • freeH (f i))) ∈
      h.defectLattice :=
  mem_defectLattice_iff.2 fun _ S ↦
    h.exists_defect_expSeries (legsComulSymbol_sum_freeH s c f) S

/-- The `K_γ` are in the lattice. -/
theorem K_mem_defectLattice [Fintype I] {R : Type*} [CommRing R] [Algebra R k] (γ : I →₀ R) :
    K D.a d γ ∈ h.defectLattice :=
  h.mk_expSeries_mem_defectLattice univ _ id

/-! ### The generators -/

/-- The defects of `H i` vanish at sets with two or more elements. -/
theorem exists_defect_H (S : Finset (Fin n)) (i : I) :
    ∃ z, h.defect S (H D.a d i) = (X : PowerSeries k) ^ (S.card - 1) • z := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨h.defect ∅ (H D.a d i), by simp⟩
  · refine ⟨if S.erase a = ∅ then tensorMk D.a d (C (inLeg a (freeH i))) else 0, ?_⟩
    conv_lhs => rw [← insert_erase ha]
    rw [defect_apply, subsetDefect_insert _ (notMem_erase a S),
      subsetDefect_congr (g' := fun _ ↦ tensorMk D.a d (C (inLeg a (freeH i)))) fun T hT ↦ ?_,
      subsetDefect_const]
    · split_ifs with he
      · rw [← card_erase_of_mem ha, he, card_empty, pow_zero, one_smul]
      · rw [smul_zero]
    · have haT : a ∉ T := fun e ↦ notMem_erase a S (hT e)
      rw [H, legsComul_mk, legsComul_mk, HAdic.extend_apply_C, HAdic.extend_apply_C,
        legsComulSymbol_insert_freeH haT, map_add, add_sub_cancel_right]

/-- The defects of `E i`. -/
theorem exists_defect_E (S : Finset (Fin n)) (i : I) :
    ∃ z, h.defect S (E D.a d i) = (X : PowerSeries k) ^ (S.card - 1) • z := by
  induction S using Finset.induction_on_min with
  | empty => exact ⟨h.defect ∅ (E D.a d i), by simp⟩
  | insert a S ha ih =>
    obtain ⟨z, hz⟩ := ih
    have haS : a ∉ S := fun e ↦ (ha a e).false
    refine ⟨(if S = ∅ then tensorMk D.a d (C (inLeg a (freeE i))) else 0) +
      (X : PowerSeries k) ^ (S.card - 1 + 1 - S.card) •
        (tensorMk D.a d (divX (expSeries (k := k) (half d i • inLeg a (freeH i)))) * z), ?_⟩
    rw [defect_apply, subsetDefect_insert _ haS,
      subsetDefect_congr (g' := fun T ↦ tensorMk D.a d (C (inLeg a (freeE i))) +
        (tensorMk D.a d (expSeries (k := k) (half d i • inLeg a (freeH i))) - 1) *
          h.legsComul T (E D.a d i)) fun T hT ↦ ?_,
      subsetDefect_add, subsetDefect_const, subsetDefect_const_mul, ← defect_apply, hz,
      tensorMk_expSeries_sub_one, smul_mul_smul_comm, card_insert_of_notMem haS,
      Nat.add_sub_cancel, smul_add, smul_smul, ← pow_add, ← pow_succ']
    · congr 1
      · split_ifs with he
        · subst he; simp
        · rw [smul_zero]
      · congr 2; omega
    · rw [E, legsComul_mk, legsComul_mk, HAdic.extend_apply_C, HAdic.extend_apply_C,
        legsComulSymbol_insert_freeE (fun l hl ↦ ha l (hT hl)), map_add, map_mul, sub_mul,
        one_mul]
      abel

/-- The defects of `F i`. -/
theorem exists_defect_F (S : Finset (Fin n)) (i : I) :
    ∃ z, h.defect S (F D.a d i) = (X : PowerSeries k) ^ (S.card - 1) • z := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨h.defect ∅ (F D.a d i), by simp⟩
  · set a := S.min' hne
    have haS : a ∈ S := S.min'_mem hne
    obtain ⟨z, hz⟩ := mem_defectLattice_iff.1
      (h.mk_expSeries_mem_defectLattice {i} (fun j ↦ -half d j) id) n (S.erase a)
    refine ⟨tensorMk D.a d (C (inLeg a (freeF i))) * z, ?_⟩
    conv_lhs => rw [← insert_erase haS]
    rw [defect_apply, subsetDefect_insert _ (notMem_erase a S),
      subsetDefect_congr (g' := fun T ↦ tensorMk D.a d (C (inLeg a (freeF i))) *
        h.legsComul T (FormalQuantumGroup.mk D.a d
          (expSeries (k := k) (∑ j ∈ {i}, (-half d j) • freeH (id j))))) fun T hT ↦ ?_,
      subsetDefect_const_mul, ← defect_apply, hz, mul_smul_comm, card_erase_of_mem haS]
    have hlt : ∀ l ∈ T, a < l := fun l hl ↦
      min'_lt_of_mem_erase_min' S hne (hT hl)
    rw [legsComul_mk_expSeries h (legsComulSymbol_sum_freeH _ _ _), F, legsComul_mk, legsComul_mk,
      HAdic.extend_apply_C, HAdic.extend_apply_C, legsComulSymbol_insert_freeF hlt, map_add,
      map_mul, add_sub_cancel_right]
    simp only [sum_singleton, id, map_smul, ← smul_sum]
    congr 3
    exact (neg_smul _ _).symm

/-- `ℏ H i` is in the lattice. -/
theorem X_smul_H_mem_defectLattice (i : I) :
    (X : PowerSeries k) • H D.a d i ∈ h.defectLattice :=
  h.X_smul_mem_defectLattice fun _ S ↦ h.exists_defect_H S i

/-- `ℏ E i` is in the lattice. -/
theorem X_smul_E_mem_defectLattice (i : I) :
    (X : PowerSeries k) • E D.a d i ∈ h.defectLattice :=
  h.X_smul_mem_defectLattice fun _ S ↦ h.exists_defect_E S i

/-- `ℏ F i` is in the lattice. -/
theorem X_smul_F_mem_defectLattice (i : I) :
    (X : PowerSeries k) • F D.a d i ∈ h.defectLattice :=
  h.X_smul_mem_defectLattice fun _ S ↦ h.exists_defect_F S i

/-! ### Commutators -/

/-- The defects of a commutator of elements of the lattice are divisible once more. -/
theorem exists_defect_commutator {x y : FormalQuantumGroup D.a d} (hx : x ∈ h.defectLattice)
    (hy : y ∈ h.defectLattice) (S : Finset (Fin n)) :
    ∃ z, h.defect S (x * y - y * x) = (X : PowerSeries k) ^ (S.card + 1) • z := by
  choose u hu using fun A : Finset (Fin n) ↦ mem_defectLattice_iff.1 hx n A
  choose v hv using fun A : Finset (Fin n) ↦ mem_defectLattice_iff.1 hy n A
  rw [map_sub, defect_mul, defect_mul]
  set P := (S.powerset ×ˢ S.powerset).filter (fun p ↦ p.1 ∪ p.2 = S) with hP
  have hswap : ∑ p ∈ P, h.defect p.1 y * h.defect p.2 x =
      ∑ p ∈ P, h.defect p.2 y * h.defect p.1 x :=
    sum_nbij' Prod.swap Prod.swap (fun p hp ↦ by simp_all [union_comm])
      (fun p hp ↦ by simp_all [union_comm]) (fun _ _ ↦ Prod.swap_swap _)
      (fun _ _ ↦ Prod.swap_swap _) fun _ _ ↦ rfl
  rw [hswap, ← sum_sub_distrib]
  refine ⟨∑ p ∈ P, if Disjoint p.1 p.2 then 0 else
    (X : PowerSeries k) ^ (p.1.card + p.2.card - (S.card + 1)) •
      (u p.1 * v p.2 - v p.2 * u p.1), ?_⟩
  rw [smul_sum]
  refine sum_congr rfl fun p hp ↦ ?_
  split_ifs with hd
  · rw [(h.commute_defect hd x y).eq, sub_self, smul_zero]
  · rw [hu, hv, smul_mul_smul_comm, smul_mul_smul_comm, ← pow_add, ← pow_add, smul_smul,
      ← pow_add, add_comm p.2.card, ← smul_sub]
    congr 2
    have := card_union_add_card_inter p.1 p.2
    rw [(mem_filter.1 hp).2] at this
    have : 0 < (p.1 ∩ p.2).card := card_pos.2 (not_disjoint_iff_nonempty_inter.1 hd)
    omega

end Canon.FormalQuantumGroup.IsStandardData

end
