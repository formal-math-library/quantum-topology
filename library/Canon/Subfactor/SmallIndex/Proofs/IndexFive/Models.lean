import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.InvariantDimension
import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.Tables
import Canon.Subfactor.SmallIndex.Proofs.GroupModel.KernelModel
import Canon.Subfactor.SmallIndex.Proofs.IndexFive.Separation

/-!
# Index five: the seven models

The boxes `(0, 2 l)` and `(1, 2 l + 1)` of the standard invariant of `R ^ G ⊆ R ^ S` are algebras
of invariant matrices on tuples of points. Their dimensions separate the five transitive groups
of degree five, and their centres show that the alternating and the symmetric group do not give
self-dual invariants.

## Main results

* `SmallIndexSubfactors.exists_groupModels`
-/

open Module MulAction
open VonNeumannAlgebra (jonesIndex)
open Subfactor

universe u

namespace SmallIndexSubfactors

/-- **The seven models of index five**: in every universe, seven irreducible inclusions of
factors of type II₁ of index five, none Temperley–Lieb–Jones and no two with isomorphic standard
invariants, each a group–subgroup subfactor or with the dual invariant of one. -/
theorem exists_groupModels :
    ∃ (H : Fin 7 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
        jonesIndex (N k) (M k) = 5 ∧ ¬ IsTemperleyLiebJones (N k) (M k)) ∧
      (∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l) ∧
      ∀ k, ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (P Q : VonNeumannAlgebra K), IsGroupSubgroupSubfactor P Q 5 ∧
          (HaveIsomorphicStandardInvariants (N k) (M k) P Q ∨
            HaveDualStandardInvariants P Q (N k) (M k)) := by
  obtain ⟨H, i₁, i₂, i₃, N, M, hbase, hact⟩ := exists_fivePointModels.{u}
  refine exists_sevenModels_of_finrank N M hbase (fun k => ?_) fun i hi h => ?_
  · obtain ⟨R, α, hR, -, hα, hP, hQ⟩ := hact k
    have := isPretransitive_fivePointGroup k
    obtain ⟨𝔄, j₁, j₂, j₃, j₄, G, hG⟩ := exists_standardInvariant (hbase k).1 (hbase k).2.1
      (hbase k).2.2.1.1 (by rw [(hbase k).2.2.2.1]; exact ENNReal.ofNat_ne_top)
    obtain ⟨e⟩ := nonempty_algEquiv_box_even (n := 5) hα hR hP hQ (exists_smul_eq _ 0) hG 2
    refine ⟨𝔄, j₁, j₂, j₃, j₄, G, hG, ?_⟩
    exact e.toLinearEquiv.finrank_eq.trans
      (finrank_invariantBlocks_tuples (G := fivePointGroup k) (X := Fin 5) 2)
  · obtain ⟨R, α, hR, -, hα, hP, hQ⟩ := hact i
    have := isPretransitive_fivePointGroup i
    obtain ⟨𝔄, j₁, j₂, j₃, j₄, G, hG⟩ := exists_standardInvariant (hbase i).1 (hbase i).2.1
      (hbase i).2.2.1.1 (by rw [(hbase i).2.2.2.1]; exact ENNReal.ofNat_ne_top)
    have hi' : i = 3 ∨ i = 4 := by simpa using hi
    obtain ⟨e₀⟩ := nonempty_algEquiv_box_even (n := 5) hα hR hP hQ (exists_smul_eq _ 0) hG 4
    obtain ⟨e₁⟩ := nonempty_algEquiv_box_odd (n := 5) hα hR hP hQ (exists_smul_eq _ 0) hG 4
    refine not_haveIsomorphic_dual_of_finrank_center_ne hG h (i := 0) (j := 8) ?_
      (haveIsomorphic_refl (hbase i).1 (hbase i).2.1 (hbase i).2.2.1.1
        (by rw [(hbase i).2.2.2.1]; exact ENNReal.ofNat_ne_top))
    rw [finrank_center_congr e₀, finrank_center_congr e₁]
    exact finrank_center_box_four_ne_five hi'

end SmallIndexSubfactors
