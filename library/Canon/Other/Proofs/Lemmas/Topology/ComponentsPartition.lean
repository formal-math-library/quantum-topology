import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Basic

/-!
# The components partition a finite set

A finite subset of a set with finitely many components is counted component by component, and
where the components near a component `Y` of another set lie in that set, those of the trace on
`Y` are those inside `Y`.

## Main results

* `Canon.finsum_ncard_connectedComponentIn_inter`
* `Canon.image_connectedComponentIn_inter_component`
-/

open Set

namespace Canon

/-- The points of a finite set, counted component by component of a larger set. -/
theorem finsum_ncard_connectedComponentIn_inter {X : Type*} [TopologicalSpace X] {C S : Set X}
    (hC : (connectedComponentIn C '' C).Finite) (hS : S.Finite) (hSC : S ⊆ C) :
    ∑ᶠ E ∈ connectedComponentIn C '' C, (E ∩ S).ncard = S.ncard := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hC, ncard_eq_toFinset_card S hS,
    Finset.card_eq_sum_card_fiberwise (f := connectedComponentIn C) (t := hC.toFinset)
      (fun x hx => hC.mem_toFinset.2 (mem_image_of_mem _ (hSC (hS.mem_toFinset.1 hx))))]
  refine Finset.sum_congr rfl fun E hE => ?_
  obtain ⟨x, hx, rfl⟩ := hC.mem_toFinset.1 hE
  rw [← ncard_coe_finset, Finset.coe_filter]
  refine congrArg Set.ncard (ext fun y => ?_)
  simp only [mem_inter_iff, hS.mem_toFinset, mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2, (connectedComponentIn_eq h.1).symm⟩,
    fun h => ⟨h.2 ▸ mem_connectedComponentIn (hSC h.1), h.1⟩⟩

/-- When the components of a set that meet a component of `B` lie in `B`, the components of its
trace there are those of its components that lie there. -/
theorem image_connectedComponentIn_inter_component {X : Type*} [TopologicalSpace X]
    {C B : Set X} {y : X} (h : ∀ z ∈ C ∩ connectedComponentIn B y, connectedComponentIn C z ⊆ B) :
    connectedComponentIn (C ∩ connectedComponentIn B y) '' (C ∩ connectedComponentIn B y) =
      {E ∈ connectedComponentIn C '' C | E ⊆ connectedComponentIn B y} := by
  have hcomp : ∀ z ∈ C ∩ connectedComponentIn B y,
      connectedComponentIn (C ∩ connectedComponentIn B y) z = connectedComponentIn C z ∧
        connectedComponentIn C z ⊆ connectedComponentIn B y := fun z hz => by
    have hsub : connectedComponentIn C z ⊆ connectedComponentIn B y := by
      rw [connectedComponentIn_eq hz.2]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hz.1) (h z hz)
    exact ⟨(connectedComponentIn_mono z inter_subset_left).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hz.1)
        (subset_inter (connectedComponentIn_subset _ _) hsub)), hsub⟩
  ext E
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz.1, (hcomp z hz).1.symm⟩, (hcomp z hz).1 ▸ (hcomp z hz).2⟩
  · rintro ⟨⟨z, hz, rfl⟩, hzY⟩
    have hz' : z ∈ C ∩ connectedComponentIn B y := ⟨hz, hzY (mem_connectedComponentIn hz)⟩
    exact ⟨z, hz', (hcomp z hz').1⟩

end Canon
