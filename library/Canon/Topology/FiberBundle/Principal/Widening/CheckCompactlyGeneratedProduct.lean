import Canon.Topology.FiberBundle.Principal
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas

open Bundle Set Topology

namespace PrincipalBundle

theorem compactlyGeneratedSpace_prod_of_locallyCompactSpace {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [CompactlyGeneratedSpace X]
    [LocallyCompactSpace Y] [T2Space Y] : CompactlyGeneratedSpace (X × Y) := by
  refine compactlyGeneratedSpace_of_continuous_maps fun {Z} _ f hf => ?_
  let σ : (Σ i : (S : CompHaus) × C(S, X), i.1) → X := fun p => p.1.2 p.2
  have hσ : IsQuotientMap σ :=
    ⟨⟨eq_compactlyGenerated (X := X)⟩,
      fun x => ⟨⟨⟨CompHaus.of PUnit, ContinuousMap.const _ x⟩, PUnit.unit⟩, rfl⟩⟩
  refine hσ.continuous_lift_prod_left ?_
  have h : Continuous fun q : Σ i : (S : CompHaus) × C(S, X), i.1 × Y =>
      f (q.1.2 q.2.1, q.2.2) := by
    refine continuous_sigma fun i => ?_
    refine continuous_from_compactlyGeneratedSpace _ fun K _ _ _ k hk => ?_
    exact hf K (fun t => (i.2 (k t).1, (k t).2))
      ((i.2.continuous.comp hk.fst).prodMk hk.snd)
  exact h.comp Homeomorph.sigmaProdDistrib.continuous

theorem compactlyGeneratedSpace_trivialization_target {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [T2Space G] {B : Type*} [TopologicalSpace B]
    (P : PrincipalBundle G B) (e : Trivialization G P.proj) [CompactlyGeneratedSpace e.baseSet] :
    CompactlyGeneratedSpace e.target := by
  have : CompactlyGeneratedSpace (e.baseSet × G) :=
    compactlyGeneratedSpace_prod_of_locallyCompactSpace
  have h : CompactlyGeneratedSpace ↥(e.baseSet ×ˢ (univ : Set G)) := by
    let φ : e.baseSet × G ≃ₜ ↥(e.baseSet ×ˢ (univ : Set G)) :=
      ((Homeomorph.refl e.baseSet).prodCongr (Homeomorph.Set.univ G).symm).trans
        (Homeomorph.Set.prod e.baseSet (univ : Set G)).symm
    exact compactlyGeneratedSpace_of_coinduced φ.continuous φ.isQuotientMap.eq_coinduced
  rw [e.target_eq]
  exact h

end PrincipalBundle
