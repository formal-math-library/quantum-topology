import Canon.RepresentationTheory.Categorification.KLR.HullGrading

noncomputable section

open QuiverHecke

namespace KLR.HullGrading.Sanity

open SimpleGraph

/-- `HullGraded` at one vertex over `ℚ`. -/
theorem hullGraded_oneVertex : (⊥ : SimpleGraph (Fin 1)).HullGraded ℚ :=
  hullGraded _ _

/-- `HullGraded` at `I = Empty` over `ZMod 1` (the zero ring): the degenerate ends. -/
theorem hullGraded_empty_zmod1 : (⊥ : SimpleGraph Empty).HullGraded (ZMod 1) :=
  hullGraded _ _

/-- Row on the bare `HullGraded`: its body, unfolded. -/
theorem hullGraded_iff_row {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k] :
    G.HullGraded k ↔ ∀ m : ℕ, DirectSum.IsInternal (G.klrGradedPart k m) :=
  Iff.rfl

/-- The part `0` on no strands holds `1`, through the graded algebra instance. -/
theorem one_mem_part_zero : (1 : (⊥ : SimpleGraph (Fin 1)).KlrHull ℚ 0) ∈
    (⊥ : SimpleGraph (Fin 1)).klrGradedPart ℚ 0 0 :=
  SetLike.GradedOne.one_mem

end KLR.HullGrading.Sanity
