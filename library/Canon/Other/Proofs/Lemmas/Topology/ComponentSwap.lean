import Mathlib.Topology.Connected.LocallyConnected

/-!
# Components after a swap

Two sets share an open part whose missing points, in each set, are next to one connected piece of
that part. Then the components of the two sets correspond, and so do marked points of the part.

## Main results

* `Canon.connectedComponentIn_inter_subset_of_nhds`: each component meets the part in one component;
* `Canon.existsUnique_mem_connectedComponentIn_of_swap`: one mark in each component.
-/

open Set Filter
open scoped Topology

namespace Canon

variable {T : Type*} [TopologicalSpace T] [LocallyConnectedSpace T] {X Z V : Set T}

/-- If the points of `X` outside an open part `Z` are next to one connected subset of `Z` only,
then each component of `X` meets `Z` in one component of `Z`. -/
theorem connectedComponentIn_inter_subset_of_nhds (hZ : IsOpen Z) (hV : IsPreconnected V)
    (hVZ : V ⊆ Z) (hnhds : ∀ p ∈ X \ Z, ∀ᶠ y in 𝓝 p, y ∈ Z → y ∈ V) {x : T} (hx : x ∈ Z) :
    connectedComponentIn X x ∩ Z ⊆ connectedComponentIn Z x := by
  have hfull : ∀ u ∈ Z, Disjoint (connectedComponentIn Z u) V →
      connectedComponentIn X u ⊆ connectedComponentIn Z u := by
    intro u hu hdis
    by_cases huX : u ∈ X
    swap
    · simp [connectedComponentIn_eq_empty huX]
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      hZ.connectedComponentIn ⟨u, mem_connectedComponentIn huX, mem_connectedComponentIn hu⟩ ?_
    rintro p ⟨hp, hpX⟩
    by_cases hpZ : p ∈ Z
    · obtain ⟨q, hqp, hqu⟩ := mem_closure_iff_nhds.1 hp _
        (hZ.connectedComponentIn.mem_nhds (mem_connectedComponentIn hpZ))
      rw [connectedComponentIn_eq hqu, ← connectedComponentIn_eq hqp]
      exact mem_connectedComponentIn hpZ
    · obtain ⟨q, hq, hqu⟩ := mem_closure_iff_nhds.1 hp _
        (hnhds p ⟨connectedComponentIn_subset _ _ hpX, hpZ⟩)
      exact absurd (hq (connectedComponentIn_subset _ _ hqu)) (Set.disjoint_left.1 hdis hqu)
  rintro y ⟨hy, hyZ⟩
  by_cases h : Disjoint (connectedComponentIn Z x) V
  · exact hfull x hx h hy
  obtain ⟨v, hvx, hv⟩ := Set.not_disjoint_iff.1 h
  by_cases h' : Disjoint (connectedComponentIn Z y) V
  · have hxX : x ∈ X := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
    have hxy : x ∈ connectedComponentIn Z y :=
      hfull y hyZ h' (connectedComponentIn_eq hy ▸ mem_connectedComponentIn hxX)
    exact absurd hv (Set.disjoint_left.1 h' (connectedComponentIn_eq hxy ▸ hvx))
  obtain ⟨w, hwy, hw⟩ := Set.not_disjoint_iff.1 h'
  rw [connectedComponentIn_eq hvx,
    connectedComponentIn_eq (hV.subset_connectedComponentIn hv hVZ hw),
    ← connectedComponentIn_eq hwy]
  exact mem_connectedComponentIn hyZ

variable {Y V' : Set T} {ι : Type*} {w : ι → T}

/-- If two sets share an open part as above and each component of the second meets the part, one
mark in each component of the first gives one mark in each component of the second. -/
theorem existsUnique_mem_connectedComponentIn_of_swap (hZ : IsOpen Z) (hZX : Z ⊆ X) (hZY : Z ⊆ Y)
    (hV : IsPreconnected V) (hVZ : V ⊆ Z) (hX : ∀ p ∈ X \ Z, ∀ᶠ y in 𝓝 p, y ∈ Z → y ∈ V)
    (hV' : IsPreconnected V') (hV'Z : V' ⊆ Z)
    (hY : ∀ p ∈ Y \ Z, ∀ᶠ y in 𝓝 p, y ∈ Z → y ∈ V')
    (hYZ : ∀ y ∈ Y, (connectedComponentIn Y y ∩ Z).Nonempty) (hw : ∀ i, w i ∈ Z)
    (hu : ∀ x ∈ X, ∃! i, w i ∈ connectedComponentIn X x) :
    ∀ y ∈ Y, ∃! i, w i ∈ connectedComponentIn Y y := by
  intro y hy
  obtain ⟨x, hxy, hxZ⟩ := hYZ y hy
  rw [connectedComponentIn_eq hxy]
  refine (existsUnique_congr fun i => ?_).1 (hu x (hZX hxZ))
  constructor <;> intro h
  · exact connectedComponentIn_mono x hZY
      (connectedComponentIn_inter_subset_of_nhds hZ hV hVZ hX hxZ ⟨h, hw i⟩)
  · exact connectedComponentIn_mono x hZX
      (connectedComponentIn_inter_subset_of_nhds hZ hV' hV'Z hY hxZ ⟨h, hw i⟩)

end Canon
