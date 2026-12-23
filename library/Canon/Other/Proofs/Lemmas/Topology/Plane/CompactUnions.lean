import Canon.Other.Proofs.Lemmas.Topology.Plane.ArcStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscImage
import Canon.Other.Proofs.Lemmas.Topology.Plane.Separation
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Unions of compact sets that do not separate the plane

Two compact sets with connected intersection, neither of which separates the plane, do not
separate it together, by Janiszewski's theorem. So finitely many pairwise disjoint ones do not,
and neither does an arc with a closed disc at each end. An embedded convex body does not
separate the plane either.

## Main results

* `Canon.isPreconnected_compl_union_of_inter`
* `Canon.isPreconnected_compl_iUnion_of_disjoint`
* `Canon.isPreconnected_compl_arc_union_discs`
* `Canon.isPreconnected_compl_image_convex`
-/

noncomputable section

open Set Metric Function

namespace Canon

/-- Compact sets with connected intersection, neither of which separates the plane, do not
separate it together. -/
theorem isPreconnected_compl_union_of_inter {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (hI : IsPreconnected (K ∩ L)) (hK' : IsPreconnected Kᶜ) (hL' : IsPreconnected Lᶜ) :
    IsPreconnected (K ∪ L)ᶜ := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  rw [compl_union] at ha hb
  refine ⟨connectedComponentIn (K ∪ L)ᶜ b, connectedComponentIn_subset _ _, ?_,
    mem_connectedComponentIn (by rwa [compl_union]), isPreconnected_connectedComponentIn⟩
  exact mem_connectedComponentIn_compl_union hK hL hI
    (hK'.subset_connectedComponentIn hb.1 Subset.rfl ha.1)
    (hL'.subset_connectedComponentIn hb.2 Subset.rfl ha.2)

/-- Finitely many pairwise disjoint compact sets, none of which separates the plane, do not
separate it together. -/
theorem isPreconnected_compl_iUnion_of_disjoint {ι : Type*} [Finite ι] {K : ι → Set ℂ}
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise (Disjoint on K))
    (hK' : ∀ i, IsPreconnected (K i)ᶜ) : IsPreconnected (⋃ i, K i)ᶜ := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, IsPreconnected (⋃ i ∈ s, K i)ᶜ by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using isPreconnected_univ
  | @insert j s hj ih =>
    rw [Finset.set_biUnion_insert]
    refine isPreconnected_compl_union_of_inter (hK j) (s.isCompact_biUnion fun i _ => hK i) ?_
      (hK' j) ih
    rw [show K j ∩ ⋃ i ∈ s, K i = ∅ from disjoint_iff_inter_eq_empty.1
      (disjoint_iUnion₂_right.2 fun i hi => hd fun h => hj (h ▸ hi))]
    exact isPreconnected_empty

/-- An arc with a closed disc at each end, the discs disjoint and each met by the arc in a
connected set, does not separate the plane. -/
theorem isPreconnected_compl_arc_union_discs {c : ℝ → ℂ} (hc : ContinuousOn c (Icc 0 1))
    (hi : InjOn c (Icc 0 1)) {p q : ℂ} {r s : ℝ}
    (hp : IsPreconnected (c '' Icc 0 1 ∩ closedBall p r))
    (hq : IsPreconnected (c '' Icc 0 1 ∩ closedBall q s))
    (hpq : Disjoint (closedBall p r) (closedBall q s)) :
    IsPreconnected (c '' Icc 0 1 ∪ closedBall p r ∪ closedBall q s)ᶜ := by
  have hC : IsCompact (c '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hc
  refine isPreconnected_compl_union_of_inter (hC.union (isCompact_closedBall p r))
    (isCompact_closedBall q s) ?_ ?_ (isPreconnected_compl_closedBall q s)
  · rwa [union_inter_distrib_right, disjoint_iff_inter_eq_empty.1 hpq, union_empty]
  · exact isPreconnected_compl_union_of_inter hC (isCompact_closedBall p r) hp
      (isPreconnected_compl_image_Icc hc hi) (isPreconnected_compl_closedBall p r)

/-- An embedded compact convex set with interior does not separate the plane. -/
theorem isPreconnected_compl_image_convex {S : Set ℂ} (hS : Convex ℝ S) (hSc : IsCompact S)
    (hne : (interior S).Nonempty) {P : ℂ → ℂ} (hc : ContinuousOn P S) (hi : InjOn P S) :
    IsPreconnected (P '' S)ᶜ := by
  obtain ⟨h, -, hS', -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hS hne hSc.isBounded
  rw [hSc.isClosed.closure_eq] at hS'
  have hm : MapsTo h.symm (closedBall (0 : ℂ) 1) S := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hS'.symm.subset hz
    simpa using hw
  have himg : (P ∘ h.symm) '' closedBall (0 : ℂ) 1 = P '' S := by
    rw [← hS', image_image]
    exact image_congr fun z _ => by simp
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have hu : ∀ z, z ∈ (P '' S)ᶜ → ¬ Bornology.IsBounded (connectedComponentIn (P '' S)ᶜ z) := by
    intro z hz
    have := not_isBounded_connectedComponentIn_compl_image_closedBall
      (hc.comp h.symm.continuous.continuousOn hm) (hi.comp h.symm.injective.injOn hm)
      (a := z) (by rw [himg]; exact hz)
    rwa [himg] at this
  have e := connectedComponentIn_eq_of_not_isBounded (hSc.image_of_continuousOn hc).isBounded
    (hu a ha) (hu b hb)
  exact ⟨_, connectedComponentIn_subset _ _, mem_connectedComponentIn ha,
    e ▸ mem_connectedComponentIn hb, isPreconnected_connectedComponentIn⟩

end Canon

end
