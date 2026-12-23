import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Profinite

/-!
# Components that reach a frontier

In a compact connected set the components of the part in a closed set reach the frontier of that
closed set, unless the part is everything.

## Main results

* `Canon.connectedComponentIn_inter_frontier_nonempty`
-/

open Set Topology

namespace Canon

/-- **Boundary bumping.** If a compact connected set leaves a closed set, each component of the
part inside reaches the frontier of the closed set. -/
theorem connectedComponentIn_inter_frontier_nonempty {N : Type*} [TopologicalSpace N] [T2Space N]
    {S X : Set N} (hS : IsPreconnected S) (hSc : IsCompact S) (hX : IsClosed X) {x : N}
    (hxS : x ∈ S) (hxX : x ∈ X) (hne : ¬ S ⊆ X) :
    (connectedComponentIn (S ∩ X) x ∩ frontier X).Nonempty := by
  by_contra hcon
  set F := S ∩ X
  have hF : IsCompact F := hSc.inter_right hX
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF
  set x' : F := ⟨x, hxS, hxX⟩
  have hZ : IsClosed (Subtype.val ⁻¹' frontier X : Set F) :=
    isClosed_frontier.preimage continuous_subtype_val
  have hdis : (Subtype.val ⁻¹' frontier X : Set F) ∩
      ⋂ s : {s : Set F // IsClopen s ∧ x' ∈ s}, (s : Set F) = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen, eq_empty_iff_forall_notMem]
    exact fun u hu => hcon ⟨u, by
      rw [connectedComponentIn_eq_image x'.2]
      exact mem_image_of_mem _ hu.2, hu.1⟩
  obtain ⟨J, hJ⟩ := hZ.isCompact.elim_finite_subfamily_closed _ (fun s => s.2.1.1) hdis
  set U : Set F := ⋂ s ∈ J, (s : Set F)
  have hU : IsClopen U := isClopen_biInter_finset fun s _ => s.2.1
  have hxU : x' ∈ U := mem_iInter₂.2 fun s _ => s.2.2
  set K : Set N := Subtype.val '' U
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU.isOpen
  have hKo : S ∩ (O ∩ interior X) = K := by
    refine Subset.antisymm (fun y ⟨hyS, hyO, hyX⟩ =>
      ⟨⟨y, hyS, interior_subset hyX⟩, hOU.subset hyO, rfl⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨u.2.1, hOU.superset hu, by_contra fun h => ?_⟩
    exact eq_empty_iff_forall_notMem.1 hJ u ⟨⟨subset_closure u.2.2, h⟩, hu⟩
  have hKX : K ⊆ X := by
    rintro _ ⟨u, -, rfl⟩
    exact u.2.2
  refine hne fun y hy => by_contra fun hyX => ?_
  obtain ⟨z, hzS, hzO, hzK⟩ := hS (O ∩ interior X) Kᶜ (hO.inter isOpen_interior)
    (hU.isClosed.isCompact.image continuous_subtype_val).isClosed.isOpen_compl
    (fun z hz => (em (z ∈ K)).imp (fun h => (hKo.superset h).2) id)
    ⟨x, hxS, (hKo.superset ⟨x', hxU, rfl⟩).2⟩ ⟨y, hy, fun h => hyX (hKX h)⟩
  exact hzK (hKo.subset ⟨hzS, hzO⟩)

end Canon
