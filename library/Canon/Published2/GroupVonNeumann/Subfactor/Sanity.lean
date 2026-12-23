import Canon.Published2.GroupVonNeumann.Algebra.Sanity
import Canon.Published2.GroupVonNeumann.ICC.Sanity
import Canon.Published2.GroupVonNeumann.Subfactor

/-!
# Tests for the subfactor of a subgroup

Its index is the index of the subgroup, both factors are of type II₁, and the smaller one contains
the translations by the elements of the subgroup only.  The words of even length in a free group on
two letters give a subfactor of index two.
-/

namespace Published2.GroupVonNeumannTests

open Published2.GroupVonNeumann
open _root_.GroupVonNeumann (GroupL2 delta)

variable {G : Type*} [Group G] (K : Subgroup G) (hK : IsICC K) (hG : IsICC G)

/-- The index of the subfactor is the index of the subgroup. -/
theorem jonesIndex_subgroupSubfactor [K.FiniteIndex] : VonNeumannAlgebra.jonesIndex
    (subgroupSubfactor K hK hG).1.1 (subgroupSubfactor K hK hG).1.2 = K.index :=
  AlgebraSanity.jonesIndex_eq K

/-- The factors of a nontrivial subgroup are of type II₁. -/
theorem isIIOneFactor [Nontrivial K] : (subgroupSubfactor K hK hG).1.1.IsIIOneFactor ∧
    (subgroupSubfactor K hK hG).1.2.IsIIOneFactor := by
  obtain ⟨k, hk⟩ := exists_ne (1 : K)
  have hk' : (k : G) ≠ 1 := fun e => hk (Subtype.ext e)
  have : Nontrivial G := ⟨⟨k, 1, hk'⟩⟩
  refine ⟨?_, AlgebraSanity.isIIOneFactor hG⟩
  change (subgroupAlgebra K).IsIIOneFactor
  rw [AlgebraSanity.subgroupAlgebra_eq]
  refine _root_.GroupVonNeumann.isIIOneFactor_groupVN K ⟨k, k.2, hk'⟩ fun g hg hg1 => ?_
  refine Set.Infinite.mono ?_ ((hK ⟨g, hg⟩ fun e => hg1 (congrArg Subtype.val e)).image
    Subtype.val_injective.injOn)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, rfl⟩ := isConj_iff.1 hx
  exact ⟨c, c.2, rfl⟩

/-- The smaller factor contains the translation by `g` exactly when `g` is in the subgroup. -/
theorem leftRegular_mem_iff (g : G) :
    (leftRegular G g).1 ∈ (subgroupSubfactor K hK hG).1.1 ↔ g ∈ K := by
  refine ⟨fun h => by_contra fun hg => ?_,
    fun hg => VonNeumannAlgebra.subset_generated _ ⟨g, hg, rfl⟩⟩
  have h₁ := (AlgebraSanity.mem_subgroupAlgebra_iff
    (VonNeumannAlgebra.subset_generated _ ⟨g, rfl⟩)).1 h g hg
  rw [RegularSanity.leftRegular_delta, mul_one, _root_.GroupVonNeumann.delta_apply_self] at h₁
  exact one_ne_zero h₁

/-- A subgroup of finite index in a group with infinite conjugacy classes has infinite conjugacy
classes. -/
theorem isICC_of_finiteIndex {G : Type*} [Group G] (hG : IsICC G) (K : Subgroup G)
    [K.FiniteIndex] : IsICC K := by
  intro h hh hfin
  refine hG h (fun e => hh (Subtype.ext e)) ((Set.finite_iUnion fun q : G ⧸ K =>
    hfin.image fun x : K => q.out * x * q.out⁻¹).subset ?_)
  rintro _ hx
  obtain ⟨c, rfl⟩ := isConj_iff.1 hx
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K c
  refine Set.mem_iUnion.2 ⟨c, k⁻¹ * h * k, isConj_iff.2 ⟨k⁻¹, by group⟩, ?_⟩
  simp [hk, mul_assoc]

/-- The parity of the length of a word in two letters. -/
def parity : FreeGroup Bool →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun _ => .ofAdd 1

/-- Half of the words have even length. -/
theorem index_ker_parity : parity.ker.index = 2 := by
  have h : Function.Surjective parity := fun x => by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective x.toAdd
    refine ⟨.of true ^ n, ?_⟩
    rw [map_zpow, parity, FreeGroup.lift_apply_of, ← ofAdd_zsmul]
    simp [hn]
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 h, Subgroup.card_top]
  simp

/-- The words of even length in two letters give a subfactor of index two, with both factors of type
II₁. The smaller factor does not contain the translation by a letter. -/
theorem exists_subgroupSubfactor_parity : ∃ hK hG,
    (subgroupSubfactor parity.ker hK hG).1.1.IsIIOneFactor ∧
      (subgroupSubfactor parity.ker hK hG).1.2.IsIIOneFactor ∧
      VonNeumannAlgebra.jonesIndex (subgroupSubfactor parity.ker hK hG).1.1
        (subgroupSubfactor parity.ker hK hG).1.2 = 2 ∧
      (leftRegular (FreeGroup Bool) (.of true)).1 ∉ (subgroupSubfactor parity.ker hK hG).1.1 := by
  have hG := ICCSanity.isICC_freeGroup Bool
  have : parity.ker.FiniteIndex := ⟨by simp [index_ker_parity]⟩
  have hK := isICC_of_finiteIndex hG parity.ker
  have : Nontrivial parity.ker := ⟨⟨.of true ^ 2, by
    rw [MonoidHom.mem_ker, map_pow, parity, FreeGroup.lift_apply_of]
    decide⟩, 1, fun e => absurd (congrArg Subtype.val e) (by decide)⟩
  obtain ⟨h, h'⟩ := isIIOneFactor parity.ker hK hG
  refine ⟨hK, hG, h, h', ?_, ?_⟩
  · rw [jonesIndex_subgroupSubfactor, index_ker_parity]
    rfl
  · rw [leftRegular_mem_iff, MonoidHom.mem_ker, parity, FreeGroup.lift_apply_of]
    decide

/-- The factor of the trivial subgroup of a free group does not contain the translation by a letter,
the factor of the free group does. -/
theorem exists_subgroupSubfactor_freeGroup : ∃ hK hG,
    (leftRegular (FreeGroup Bool) (.of true)).1 ∉
        (subgroupSubfactor (⊥ : Subgroup (FreeGroup Bool)) hK hG).1.1 ∧
      (leftRegular (FreeGroup Bool) (.of true)).1 ∈
        (subgroupSubfactor (⊥ : Subgroup (FreeGroup Bool)) hK hG).1.2 := by
  have hK : IsICC (⊥ : Subgroup (FreeGroup Bool)) := fun h hh => absurd (Subsingleton.elim h 1) hh
  refine ⟨hK, ICCSanity.isICC_freeGroup Bool, ?_, VonNeumannAlgebra.subset_generated _ ⟨_, rfl⟩⟩
  rw [leftRegular_mem_iff, Subgroup.mem_bot]
  exact FreeGroup.of_ne_one _

end Published2.GroupVonNeumannTests
