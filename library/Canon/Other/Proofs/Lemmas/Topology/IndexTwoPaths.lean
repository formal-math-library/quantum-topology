import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.Index

/-!
# Paths relative to a subspace with group of index two

Of two path classes with one start and with all ends in a path-connected space mapped in with
group of index two, one comes from that space, or else the class between their ends does.

## Main results

* `Canon.exists_map_eq_of_index_two`
-/

open Path.Homotopic (Quotient)

namespace Canon

/-- When the image of the group of `A` has index two in that of `X`, one of the three path classes
between the images of three points of `A` comes from `A`. -/
theorem exists_map_eq_of_index_two {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [PathConnectedSpace A] (ι : C(A, X)) {a : A}
    (h : (FundamentalGroup.map ι a).range.index = 2) {b c : A} (β : Quotient (ι a) (ι b))
    (γ : Quotient (ι a) (ι c)) :
    (∃ η : Quotient a b, η.map ι = β) ∨ (∃ η : Quotient a c, η.map ι = γ) ∨
      ∃ η : Quotient b c, η.map ι = β.symm.trans γ := by
  let p : Quotient a b := .mk (PathConnectedSpace.somePath a b)
  let q : Quotient a c := .mk (PathConnectedSpace.somePath a c)
  let g : FundamentalGroup X (ι a) := β.trans (p.map ι).symm
  let g' : FundamentalGroup X (ι a) := γ.trans (q.map ι).symm
  by_cases hg : g ∈ (FundamentalGroup.map ι a).range
  · obtain ⟨e, he⟩ := hg
    refine .inl ⟨e.toPath.trans p, ?_⟩
    have he' : e.toPath.map ι = β.trans (p.map ι).symm := he
    rw [quotient_map_trans, he', Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  by_cases hg' : g' ∈ (FundamentalGroup.map ι a).range
  · obtain ⟨e, he⟩ := hg'
    refine .inr (.inl ⟨e.toPath.trans q, ?_⟩)
    have he' : e.toPath.map ι = γ.trans (q.map ι).symm := he
    rw [quotient_map_trans, he', Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  obtain ⟨e, he⟩ := (Subgroup.mul_mem_iff_of_index_two h).2
    (iff_of_false hg' (mt inv_mem_iff.1 hg) : g' ∈ _ ↔ g⁻¹ ∈ _)
  refine .inr (.inr ⟨(p.symm.trans e.toPath).trans q, ?_⟩)
  have he' : e.toPath.map ι = (β.trans (p.map ι).symm).symm.trans (γ.trans (q.map ι).symm) := he
  rw [quotient_map_trans, quotient_map_trans, quotient_map_symm, he']
  generalize p.map ι = P
  induction β using Path.Homotopic.Quotient.ind with | mk u => ?_
  induction P using Path.Homotopic.Quotient.ind with | mk v => ?_
  have hv : (Path.Homotopic.Quotient.mk u |>.trans (Quotient.symm (.mk v))).symm =
      (Path.Homotopic.Quotient.mk v).trans (Quotient.symm (.mk u)) := by
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm, Path.symm_symm]
  simp [hv, ← Path.Homotopic.Quotient.trans_assoc]
  simp [Path.Homotopic.Quotient.trans_assoc]

end Canon
