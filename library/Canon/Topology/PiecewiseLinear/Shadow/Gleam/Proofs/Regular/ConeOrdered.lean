/-
Sets of vertices built by cones.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LocalLinks

/-!
# Sets of vertices built by cones

A set of vertices is cone ordered when its vertices can be put down one after another so that, at
each step after the first, the faces of the link of the new vertex with all vertices already down
form a cone with one of these as apex.  A set whose faces form a cone is cone ordered.

## Main results

* `HandleCalculus.IsConeOrdered`: the notion.
* `HandleCalculus.isConeOrdered_of_cone`: cones.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The set of vertices is built from one vertex by adding vertices one at a time, the earlier
vertices making a cone in the link of each new one. -/
inductive IsConeOrdered (T : SimplicialComplex ℝ E) : Set E → Prop
  | single {v : E} : {v} ∈ T.faces → IsConeOrdered T {v}
  | insert {V : Set E} {v a : E} : IsConeOrdered T V → {v} ∈ T.faces → v ∉ V → a ∈ V →
      {a} ∈ (T.link {v}).faces →
      (∀ u ∈ (T.link {v}).faces, ↑u ⊆ V → Insert.insert a u ∈ (T.link {v}).faces) →
      IsConeOrdered T (Insert.insert v V)

/-- A set whose faces form a cone is cone ordered. -/
theorem isConeOrdered_of_cone {T : SimplicialComplex ℝ E} (hT : T.faces.Finite) {V : Set E} {a : E}
    (haV : a ∈ V) (ha : {a} ∈ T.faces) (hcone : ∀ u ∈ T.faces, ↑u ⊆ V → insert a u ∈ T.faces) :
    IsConeOrdered T {w | w ∈ V ∧ {w} ∈ T.faces} := by
  classical
  have hfin : {w | w ∈ V ∧ {w} ∈ T.faces}.Finite :=
    (hT.biUnion fun s _ ↦ s.finite_toSet).subset fun w hw ↦
      mem_biUnion (x := {w}) hw.2 (Finset.mem_singleton_self w)
  suffices key : ∀ S : Finset E, (∀ w ∈ S, w ∈ V ∧ {w} ∈ T.faces ∧ w ≠ a) →
      IsConeOrdered T (insert a (S : Set E)) by
    convert key (hfin.toFinset.erase a) fun w hw ↦ by
      obtain ⟨hne, hw⟩ := Finset.mem_erase.1 hw
      exact ⟨(hfin.mem_toFinset.1 hw).1, (hfin.mem_toFinset.1 hw).2, hne⟩ using 1
    ext w
    by_cases h : w = a <;> simp [h, haV, ha]
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simpa using IsConeOrdered.single ha
  | insert v S hvS ih =>
    intro h
    obtain ⟨hvV, hv, hva⟩ := h v (Finset.mem_insert_self v S)
    rw [Finset.coe_insert, insert_comm]
    have hedge : insert a ({v} : Finset E) ∈ T.faces := hcone {v} hv (by simpa using hvV)
    have hdisj : Disjoint ({v} : Finset E) {a} := by simpa using hva
    refine .insert (a := a) (ih fun w hw ↦ h w (Finset.mem_insert_of_mem hw)) hv
      (by simp [hva, hvS]) (mem_insert a _)
      ⟨ha, hdisj, by rwa [← Finset.insert_eq, Finset.pair_comm]⟩ fun u hu huS ↦ ?_
    have huV : ↑({v} ∪ u) ⊆ V := by
      rw [Finset.coe_union, Finset.coe_singleton]
      refine union_subset (singleton_subset_iff.2 hvV) (huS.trans ?_)
      exact insert_subset haV fun w hw ↦ (h w (Finset.mem_insert_of_mem hw)).1
    have := hcone _ hu.2.2 huV
    refine ⟨T.down_closed this (Finset.insert_subset_insert a Finset.subset_union_right)
      (Finset.insert_nonempty a u), ?_, ?_⟩
    · rw [Finset.disjoint_insert_right, Finset.mem_singleton]
      exact ⟨Ne.symm hva, hu.2.1⟩
    · rwa [Finset.union_insert]

end HandleCalculus
