/-
Tests of the truncation of a complete hyperbolic 3-manifold at some of its cusps.
-/
import Canon.Published2.Cusp.TruncationAt
import Canon.Hyperbolic.CompactCore.Sanity

/-!
# Tests of the truncation at some of the cusps

* `truncationAt_univ`, `truncationAt_empty`, `truncationAt_union`, `truncationAt_eq_union`: the
  truncation at all the cusps is the compact core, that at none is the manifold itself; cusps can
  be truncated one after the other, and the cusps outside the set stay in the manifold.
* `proj_mem_truncationAt_iff`: the points of `H³` over the truncation.
* `isClosed_truncationAt`, `isTopologicalManifold_truncationAt`, `boundary_truncationAt`,
  `interior_truncationAt`: it is a closed subset and a 3-manifold with boundary, whose boundary is
  the union of the horospherical tori of the truncated cusps.
* `isCompact_truncationAt_iff`: it is compact only if every cusp is truncated.
* `proj_mem_truncationAt_picardModel_iff`: its points above the cusp at infinity of a congruence
  subgroup of the Picard group.
-/

namespace Published2.Cusp.TruncationAtTest

open Hyperbolic Hyperbolic.CompleteStructure Set

universe u

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
  {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}

/-- The truncation at all the cusps is the compact core. -/
theorem truncationAt_univ (hg : B.IsHoroballSystem g) :
    truncationAt S hg univ = S.truncation hg := by
  simp [truncationAt, truncation]

/-- Truncating no cusp leaves the whole manifold. -/
theorem truncationAt_empty (hg : B.IsHoroballSystem g) : truncationAt S hg ∅ = univ := by
  simp [truncationAt]

/-- Cusps can be truncated one after the other. -/
theorem truncationAt_union (hg : B.IsHoroballSystem g) (F F' : Set (Fin k)) :
    truncationAt S hg (F ∪ F') = truncationAt S hg F ∩ truncationAt S hg F' := by
  simp only [truncationAt, biUnion_union, compl_union]

/-- The truncation at some of the cusps consists of the compact core and the neighbourhoods of the
other cusps. -/
theorem truncationAt_eq_union (hg : B.IsHoroballSystem g) (F : Set (Fin k)) :
    truncationAt S hg F = S.truncation hg ∪ ⋃ i ∈ Fᶜ, S.horoballNeighbourhood hg i :=
  (hg.truncation_union_biUnion_compl F).symm

/-- A point of `H³` lies over the truncation exactly when no element of the group moves it into the
open horoball of a truncated cusp. -/
theorem proj_mem_truncationAt_iff (hg : B.IsHoroballSystem g) (F : Set (Fin k))
    (p : UpperHalfSpace) :
    S.proj p ∈ truncationAt S hg F ↔ ∀ i ∈ F, ∀ γ ∈ S.Γ, γ p ∉ horoball (g i) := by
  simp [truncationAt, proj_mem_horoballNeighbourhood_iff]

/-- The truncation is a closed subset of the manifold. -/
theorem isClosed_truncationAt (hg : B.IsHoroballSystem g) (F : Set (Fin k)) :
    IsClosed (truncationAt S hg F) :=
  isClosed_compl_iff.2 (isOpen_biUnion fun i _ => S.isOpen_horoballNeighbourhood hg i)

/-- The truncation is a 3-manifold with boundary. -/
theorem isTopologicalManifold_truncationAt (hg : B.IsHoroballSystem g) (F : Set (Fin k)) :
    TopManifold.IsTopologicalManifold 3 (truncationAt S hg F) := by
  rw [truncationAt_eq_union]
  exact hg.isTopologicalManifold_truncation F

/-- The boundary of the truncation is the union of the horospherical tori of the truncated
cusps. -/
theorem boundary_truncationAt (hg : B.IsHoroballSystem g) (F : Set (Fin k)) :
    TopManifold.boundary 3 (truncationAt S hg F) = ⋃ i : F, Subtype.val ⁻¹' S.horotorus hg i := by
  rw [truncationAt_eq_union]
  exact hg.boundary_truncation_union_biUnion_compl F

/-- The interior of the truncation is the complement of the closed horoball neighbourhoods of the
truncated cusps. -/
theorem interior_truncationAt (hg : B.IsHoroballSystem g) (F : Set (Fin k)) :
    interior (truncationAt S hg F) = (⋃ i ∈ F, S.proj '' closedHoroball (g i))ᶜ := by
  rw [truncationAt, interior_compl, (toFinite F).closure_biUnion]
  simp_rw [horoballNeighbourhood, hg.closure_proj_image_horoball]

/-- The truncation is compact only if every cusp is truncated. -/
theorem isCompact_truncationAt_iff (hg : B.IsHoroballSystem g) (F : Set (Fin k)) :
    IsCompact (truncationAt S hg F) ↔ F = univ := by
  rw [truncationAt_eq_union, hg.isCompact_truncation_union_biUnion_iff]

/-- For the horoballs of height two about the six cusps of the congruence subgroup of level
`2 + i` of the Picard group, a point `(z, t)` with `t ≥ 2` above the cusp at infinity lies in the
truncation at a set of cusps exactly when this cusp is not truncated or `t = 2`. -/
theorem proj_mem_truncationAt_picardModel_iff (B : picardModel.CuspBasis 6)
    (hg : B.IsHoroballSystem fun i => Picard.cuspCoord i * dilationMatrix 2 two_pos)
    (F : Set (Fin 6)) {p : UpperHalfSpace} (hp : 2 ≤ p.t) :
    picardModel.proj p ∈ truncationAt picardModel hg F ↔ 0 ∉ F ∨ p.t = 2 := by
  obtain ⟨h₁, h₂⟩ := proj_mem_truncation_picardModel_iff B hg hp
  rw [truncationAt_eq_union, mem_union, h₂]
  constructor
  · rintro (h | h)
    · exact .inr h
    · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 h
      refine or_iff_not_imp_left.2 fun h0 => ?_
      have h0 := not_not.1 h0
      refine le_antisymm (not_lt.1 fun hlt => ?_) hp
      exact disjoint_left.1 (hg.disjoint_horoballNeighbourhood fun h : i = 0 => hi (h ▸ h0)) hpi
        (h₁.2 hlt)
  · rintro (h | h)
    · rcases hp.eq_or_lt with h2 | h2
      · exact .inl h2.symm
      · exact .inr (mem_iUnion₂.2 ⟨0, h, h₁.2 h2⟩)
    · exact .inl h

end Published2.Cusp.TruncationAtTest
