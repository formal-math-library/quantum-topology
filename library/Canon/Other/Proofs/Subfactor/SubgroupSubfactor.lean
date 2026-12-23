import Canon.Other.Proofs.Subfactor.Basic
import Canon.Other.Proofs.Subfactor.GroupFactor

/-!
# The subfactor of an ICC subgroup

An ICC subgroup `H` of an ICC group `G` gives the subfactor `L(H) ⊆ L(G)`.

## Main definitions

* `Canon.GroupAlgebra.subgroupSubfactor H`: the subfactor `L(H) ⊆ L(G)`.
-/

universe u

namespace Canon

namespace GroupAlgebra

variable {G : Type u} [Group G]

theorem isVonNeumannSubalgebra_subgroupSubalgebra (H : Subgroup G) :
    IsVonNeumannSubalgebra (M := (groupVonNeumannAlgebra G).toStarSubalgebra)
      (subgroupSubalgebra H) :=
  exists_limit_mem_subgroupSubalgebra H

/-- The subfactor `L(H) ⊆ L(G)` of a non-trivial ICC subgroup `H` of an ICC group.
-/
noncomputable def subgroupSubfactor [IsICC G] [Nontrivial G] (H : Subgroup G) [IsICC H]
    [Nontrivial H] : Subfactor (groupVonNeumannAlgebra G).toStarSubalgebra where
  toStarSubalgebra := subgroupSubalgebra H
  isVonNeumannSubalgebra := isVonNeumannSubalgebra_subgroupSubalgebra H
  center_eq' := by
    classical
    refine Set.Subset.antisymm
      (fun a ha => ⟨(a.1.1 : Op G) (delta 1) 1, ?_⟩) ?_
    · refine Subtype.ext (Subtype.ext ?_)
      refine (Algebra.algebraMap_eq_smul_one (A := Op G) _).trans
        (eq_smul_one_of_support a.1.2 fun g hg => ?_).symm
      by_cases hgH : g ∈ H
      · refine apply_single_one_eq_zero a.1.2 (K := (H : Set G)) (fun k hk => ?_) ?_
        · have hk' : (⟨leftRegular G k, leftRegular_mem k⟩ :
              (groupVonNeumannAlgebra G).toStarSubalgebra) ∈ subgroupSubalgebra H :=
            mem_subgroupSubalgebra_iff.2 fun z hz =>
              (((StarSubalgebra.mem_centralizer_iff ℂ).1 hz _ ⟨k, hk, rfl⟩).1).symm
          exact congrArg (fun x => x.1.1) (ha.comm ⟨_, hk'⟩).eq.symm
        · refine ((IsICC.infinite_conjClass (⟨g, hgH⟩ : H) fun h =>
            hg (congrArg Subtype.val h)).image Subtype.val_injective.injOn).mono ?_
          rintro _ ⟨k, hk, rfl⟩
          obtain ⟨c, rfl⟩ := isConj_iff.1 hk
          exact ⟨c, c.2, rfl⟩
      · exact apply_single_one_eq_zero_of_notMem a.2 hgH
    · rintro _ ⟨c, rfl⟩
      exact Set.algebraMap_mem_center c
  not_finiteDimensional' h := by
    classical
    have := IsICC.infinite H
    have hmem : ∀ k : H, (⟨leftRegular G k.1, leftRegular_mem k.1⟩ :
        (groupVonNeumannAlgebra G).toStarSubalgebra) ∈ subgroupSubalgebra H := fun k =>
      mem_subgroupSubalgebra_iff.2 fun z hz =>
        (((StarSubalgebra.mem_centralizer_iff ℂ).1 hz _ ⟨k.1, k.2, rfl⟩).1).symm
    have key : LinearIndependent ℂ fun k : H => (⟨_, hmem k⟩ : subgroupSubalgebra H) := by
      rw [linearIndependent_iff']
      intro s c hc
      refine linearIndependent_iff'.1
        ((linearIndependent_leftRegular G).comp _ Subtype.val_injective) s c ?_
      simpa using congrArg (fun x : subgroupSubalgebra H => (x.1.1 : Op G)) hc
    exact Infinite.not_finite key.finite

end GroupAlgebra

end Canon
