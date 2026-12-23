/-
The developments of the lifts have faithful holonomy.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Chain
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.Class

/-!
# The developments of lifts

The development of chosen lifts with their ideal vertices is a lift development, so its holonomy
vanishes exactly on boundaries.

## Main results

* `SpineCalculus.isLiftDevelopment_cuspDevelopment`
* `SpineCalculus.IsLiftDevelopment.isFaithful`: the holonomy vanishes exactly on boundaries.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.CompleteStructure
open scoped MatrixGroups Manifold OnePoint

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  [CompactSpace M] {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ}
  {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (hS : S.IsOriented)
  (h : S.IsCuspCoordinates m l g a b)

/-- The development of chosen lifts is a lift development. -/
theorem isLiftDevelopment_cuspDevelopment (v : T.Lift S → Fin 4 → OnePoint ℂ)
    (hv : ∀ L : T.Lift S, L.HasIdealVertices (v L))
    (hp : ∀ L a, IsParabolicFixedPoint S.Γ (v L a)) :
    IsLiftDevelopment hS (Lift.cuspDevelopment hS v hv hp) :=
  ⟨Lift.base, Lift.base_tet, fun t b => (Lift.exists_deck t b).choose_spec,
    fun t => hv (Lift.base t)⟩

variable {D : letI := cuspAction hS; Development T S.Γ S.Cusp} {r : ℕ}

/-- **The holonomy of a lift development vanishes exactly on boundaries.** -/
theorem IsLiftDevelopment.isFaithful (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hD : IsLiftDevelopment hS D) (hT : T.IsOrientedIdeal) :
    (letI := cuspAction hS; D.IsFaithful (cuspShift hS h)) := by
  let := cuspAction hS
  intro φ
  refine ⟨fun he => ?_, fun hφ => ?_⟩
  · have := hD.mk_eq_of_holonomy_eq hS h hM hT φ 0 (he.trans (map_zero _).symm)
    exact AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff φ).1 this)
  · obtain ⟨C⟩ := hM.elim fun Tb => nonempty_cuspCover Tb S h
    obtain ⟨ℓ, hℓ⟩ := exists_isTorusCoordinates_cuspCover (C := C)
    rw [hD.holonomy_eq hS h hℓ hT.1 hT, (QuotientAddGroup.eq_zero_iff φ).2
      (AddSubgroup.mem_addSubgroupOf.2 hφ), map_zero, map_zero, map_zero]

end SpineCalculus

end
