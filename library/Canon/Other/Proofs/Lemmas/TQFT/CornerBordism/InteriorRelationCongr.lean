import Canon.Other.Proofs.TQFT.CornerBordism.InteriorRelation

/-!
# The boundary relation on interior classes depends only on the class of a bordism with corners
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.CornerBordism

variable {X Y : ClosedOrientedManifold 1} {W W' : Bordism X Y} {M M' : CornerBordism W W'}

theorem IsEquivalent.interiorRelation_le (h : IsEquivalent M M') :
    M'.interiorRelation ≤ M.interiorRelation := by
  obtain ⟨φ, -, hb, ht, hi, ho⟩ := h
  intro p hp
  obtain ⟨z, hz, h₁, h₂⟩ := M'.mem_interiorRelation.1 hp
  let f : C(M.carrier, M'.carrier) := ⟨φ, φ.continuous⟩
  have eb : f.comp M.botInclusion = M'.botInclusion :=
    ContinuousMap.ext fun w ↦ (hb w).self_of_nhds
  have et : f.comp M.topInclusion = M'.topInclusion :=
    ContinuousMap.ext fun w ↦ (ht w).self_of_nhds
  have ei : f.comp M.inSideInclusion = M'.inSideInclusion :=
    ContinuousMap.ext fun w ↦ (hi w).self_of_nhds
  have eo : f.comp M.outSideInclusion = M'.outSideInclusion :=
    ContinuousMap.ext fun w ↦ (ho w).self_of_nhds
  refine M.mem_interiorRelation.2 ⟨RealFirstCohomology.map f z, ⟨?_, ?_⟩, ?_, ?_⟩
  · show RealFirstCohomology.map _ _ = 0
    rw [RealFirstCohomology.map_map, ei]
    exact hz.1
  · show RealFirstCohomology.map _ _ = 0
    rw [RealFirstCohomology.map_map, eo]
    exact hz.2
  · rw [RealFirstCohomology.map_map, eb, h₁]
  · rw [RealFirstCohomology.map_map, et, h₂]

/-- Equivalent bordisms with corners have the same relation of interior classes. -/
theorem IsEquivalent.interiorRelation_eq (h : IsEquivalent M M') :
    M.interiorRelation = M'.interiorRelation :=
  le_antisymm h.symm.interiorRelation_le h.interiorRelation_le

end Canon.CornerBordism

end
