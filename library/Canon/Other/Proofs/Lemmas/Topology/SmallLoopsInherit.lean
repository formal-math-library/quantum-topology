import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# Small loops in retracts and components

Retracts and components of locally path connected spaces in which small loops are null-homotopic
are of the same kind.

## Main results

* `Canon.exists_nhds_loops_nullhomotopic_of_retraction`
* `Canon.exists_nhds_loops_nullhomotopic_connectedComponent`
-/

noncomputable section

open Set Topology

namespace Canon

variable {U Y : Type*} [TopologicalSpace U] [TopologicalSpace Y]

/-- A retract of a locally path connected space is locally path connected. -/
theorem locallyPathConnectedSpace_of_retraction [LocallyPathConnectedSpace U] (j : C(Y, U))
    (r : C(U, Y)) (h : ∀ y, r (j y) = y) : LocallyPathConnectedSpace Y :=
  (IsQuotientMap.of_inverse j.continuous r.continuous h).locallyPathConnectedSpace

/-- In a retract of a space in which small loops are null-homotopic they are so too. -/
theorem exists_nhds_loops_nullhomotopic_of_retraction
    (hloc : ∀ x : U, ∃ N ∈ 𝓝 x, ∀ (a : U) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (j : C(Y, U)) (r : C(U, Y)) (h : ∀ y, r (j y) = y) (y : Y) :
    ∃ N ∈ 𝓝 y, ∀ (a : Y) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) := by
  obtain ⟨N, hN, hl⟩ := hloc (j y)
  refine ⟨j ⁻¹' N, j.continuous.continuousAt.preimage_mem_nhds hN, fun a l hla => ?_⟩
  have h' := ((hl (j a) (l.map j.continuous) (range_subset_iff.2 fun t =>
    hla (mem_range_self t))).map r).pathCast (h a).symm (h a).symm
  convert h' using 1
  · exact Path.ext (funext fun t => (h (l t)).symm)
  · exact Path.ext (funext fun t => (h a).symm)

/-- In a component of a locally connected space in which small loops are null-homotopic they are
so too. -/
theorem exists_nhds_loops_nullhomotopic_connectedComponent [LocallyConnectedSpace U]
    (hloc : ∀ x : U, ∃ N ∈ 𝓝 x, ∀ (a : U) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (x : U) (y : connectedComponent x) :
    ∃ N ∈ 𝓝 y, ∀ (a : connectedComponent x) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := by
  obtain ⟨N, hN, hl⟩ := hloc y
  refine ⟨Subtype.val ⁻¹' N, continuous_subtype_val.continuousAt.preimage_mem_nhds hN,
    fun a l hla => Path.Homotopic.Quotient.exact ?_⟩
  let j : C(connectedComponent x, U) := ⟨Subtype.val, continuous_subtype_val⟩
  refine (bijective_quotient_map_of_isClopen_range (j := j) IsEmbedding.subtypeVal
    (show IsClopen (range Subtype.val) by
      rw [Subtype.range_coe]
      exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩) a a).1 ?_
  exact Path.Homotopic.Quotient.eq.2 (hl a (l.map continuous_subtype_val)
    (range_subset_iff.2 fun t => hla (mem_range_self t)))

end Canon

end
