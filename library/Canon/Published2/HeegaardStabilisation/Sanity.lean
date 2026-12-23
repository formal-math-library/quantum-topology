/-
Tests for the stabilisation of a pointed Heegaard diagram at a given point.
-/
import Canon.FloerAnalysis.Moves.Sanity
import Canon.Published2.HeegaardStabilisation

/-!
# Tests for the stabilisation of a Heegaard diagram at a point

The stabilisations are those at some point; the point is determined by the diffeomorphism; genus and
number of circles go up by one; the torus as a stabilisation of the sphere at `∞`; no stabilisation
is at a point of a circle.
-/

namespace Published2.HeegaardStabilisation.Sanity

open Set FloerAnalysis

open scoped Manifold ContDiff

section General

variable {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface} {p q : D.Surface}

/-- A stabilisation is one at some point. -/
theorem isStabilisation_iff :
    PointedDiagram.IsStabilisation D z D' z' ↔ ∃ p, IsStabilisationAt D z D' z' p := by
  constructor
  · rintro ⟨p, a, b, c, f, hp, hc, hs, ht, hf, hf', ho, hl, hu, hw, hz⟩
    exact ⟨p, f, hp, hs, hz, hw, hf, hf', ho, a, b, ⟨c, hc⟩, ht, hl, hu⟩
  · rintro ⟨p, f, hp, hs, hz, hw, hf, hf', ho, a, b, ⟨c, hc⟩, ht, hl, hu⟩
    exact ⟨p, a, b, c, f, hp, hc, hs, ht, hf, hf', ho, hl, hu, hw, hz⟩

/-- The diffeomorphism determines the point of the sum. -/
theorem eq_of_isSumMap {f : OpenPartialHomeomorph D.Surface D'.Surface}
    (hp : IsSumMap D z D' z' p f) (hq : IsSumMap D z D' z' q f) : p = q :=
  singleton_injective (compl_injective (hp.source_eq.symm.trans hq.source_eq))

/-- The number of basepoints stays, the numbers of circles and the genus go up by one. -/
theorem card_eq (h : IsStabilisationAt D z D' z' p) :
    D'.k = D.k ∧ D'.d = D.d + 1 ∧ D'.genus = D.genus + 1 :=
  PointedDiagram.IsStabilisation.card_eq _ _ _ _ (isStabilisation_iff.2 ⟨p, h⟩)

/-- Without further points in the old diagram there are none in the new one. -/
theorem eq_empty_of_isStabilisationAt (h : IsStabilisationAt D ∅ D' z' p) : z' = ∅ := by
  obtain ⟨f, hf⟩ := h
  rw [← hf.image_further, image_empty]

/-- There is no stabilisation at a point of a circle. -/
theorem not_isStabilisationAt_lower (i : Fin D.d) (u : Circle) :
    ¬IsStabilisationAt D z D' z' (D.lower i u) := fun ⟨_, hf⟩ =>
  hf.notMem (.inl (.inl (.inl (mem_iUnion.2 ⟨i, u, rfl⟩))))

end General

section Sphere

open StabilisedSphere

/-- **Example.** The sphere with two circles and two basepoints, stabilised at the point `∞`. -/
theorem isSumMap_sphere {z : Set (OnePoint ℂ)} (hz : OnePoint.infty ∉ z) :
    IsSumMap baseDiagram z stabilisedDiagram (sumMap '' z) OnePoint.infty sumMap where
  notMem h := h.elim infty_notMem_baseDiagram hz
  source_eq := rfl
  image_further := rfl
  image_w := image_sumMap_w
  contMDiffOn := contMDiffOn_sumMap
  contMDiffOn_symm := contMDiffOn_sumMap_symm
  isOrientationPreservingOn _ hx := det_mfderiv_sumMap_pos hx
  exists_circles := ⟨(1 : Fin 2), (1 : Fin 2), ⟨_, range_firstCircle_inter⟩, rfl,
    range_lower_stabilisedDiagram, range_upper_stabilisedDiagram⟩

/-- Without further points, and so a stabilisation at `∞`. -/
theorem isStabilisationAt_sphere :
    IsStabilisationAt baseDiagram ∅ stabilisedDiagram ∅ OnePoint.infty :=
  ⟨sumMap, (image_empty sumMap) ▸ isSumMap_sphere (notMem_empty _)⟩

/-- **Non-example.** With the mirror image of a segment in place of the segment it is no
stabilisation, at any point: the orientation is against it. -/
theorem not_isStabilisationAt_mirror (p : OnePoint ℂ) :
    ¬IsStabilisationAt baseDiagram (segmentAt 1) stabilisedDiagram (sumMap '' segmentAt (-1)) p :=
  fun h => FloerAnalysis.not_isStabilisation_mirror (isStabilisation_iff.2 ⟨p, h⟩)

/-- **Non-example.** If all points are marked, none is left for the sum. -/
theorem not_isStabilisationAt_univ (D D' : PointedDiagram) (z' : Set D'.Surface) (p : D.Surface) :
    ¬IsStabilisationAt D univ D' z' p := fun ⟨_, hf⟩ => hf.notMem (.inr (mem_univ p))

end Sphere

end Published2.HeegaardStabilisation.Sanity
