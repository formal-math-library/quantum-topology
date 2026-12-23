/-
Tests for the standard closed oriented surfaces.
-/
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.Links2.StandardSurface.Handlebody
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel
import Canon.Lemmas.Surface.DiscType
import Canon.Published2.StandardSurface
import Canon.Surface.Basic.Witnesses.Genus

/-!
# Tests for the standard closed oriented surfaces

The standard surface of genus `g` is a connected closed surface of genus `g` and of no other, it is
the frontier of the standard handlebody, and it carries the boundary orientation: it is the
oriented boundary of the handlebody, and leaving the handlebody completes a positive pair of
tangent vectors to a positive frame of three-space.
-/

namespace Published2.StandardSurfaceTests

open scoped Manifold ContDiff
open Function Set BordismB

/-! ### The surface -/

/-- The points of the standard surface are those of the frontier of the standard handlebody. -/
theorem carrier_eq (g : ℕ) :
    (standardSurface g).carrier = (frontier (Manifold3.smoothHandlebody g) :) := by
  have h : frontier (Manifold3.smoothHandlebody g) = Surface.standard g :=
    Manifold3.frontier_smoothHandlebody g
  rw [h]
  rfl

/-- The standard surface of genus `g` is a closed surface of genus `g` and of no other genus. -/
theorem isOfType_standardSurface_iff (g g' : ℕ) :
    Surface.IsOfType (standardSurface g).carrier g' 0 0 ↔ g' = g :=
  Surface.isOfType_standard_iff

/-- Standard surfaces of different genus are not homeomorphic. -/
theorem isEmpty_homeomorph {g g' : ℕ} (h : g ≠ g') :
    IsEmpty ((standardSurface g).carrier ≃ₜ (standardSurface g').carrier) :=
  ⟨fun e => h (Surface.eq_of_homeomorph_standard e)⟩

/-- The standard surface of genus zero is the unit sphere. -/
theorem carrier_zero :
    (standardSurface 0).carrier = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [← Surface.standard_zero_eq_sphere]
  rfl

/-! ### The orientation -/

/-- **The standard surface is the oriented boundary of the standard handlebody**: there is a bordism
from the empty surface to it, and an injective smooth map of the bordism onto the handlebody which
preserves orientation and is the inclusion on the end. -/
theorem exists_handlebody (g : ℕ) :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 2) (standardSurface g))
      (j : W.carrier → EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ j ∧ Injective j ∧ range j = Manifold3.smoothHandlebody g ∧
        (∀ w ∈ (𝓡∂ (2 + 1)).interior W.carrier,
          W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) j w) ∧
        ∀ x : Surface.standard g, j (W.outEnd x) = x :=
  exists_handlebody_bordism g

/-- A thickening of the standard surface which leaves the handlebody in the direction of the line
preserves orientation. -/
theorem exists_preserves_standardThickening (g : ℕ) :
    ∃ δ > 0, Injective (QuantumRep.standardThickening g δ) ∧
      ((standardSurface g).orientation.prod Manifold.lineOrientation).Preserves
        (Manifold.Orientation.euclidean 3) (QuantumRep.standardThickening g δ) := by
  obtain ⟨δ, hδ, hinj, h, -⟩ :=
    QuantumRep.exists_standardThickening_preserves g isOpen_univ (subset_univ _)
  exact ⟨δ, hδ, hinj, h⟩

/-- The half turn about the axis of the handlebody preserves the orientation. -/
theorem preserves_halfTurn (g : ℕ) :
    (standardSurface g).orientation.Preserves (standardSurface g).orientation
      (Surface.standardHalfTurn g) :=
  Surface.preserves_standardHalfTurn g

/-- The reflection of the handlebody reverses the orientation, so the standard surface is
diffeomorphic to the same surface with the opposite orientation. -/
theorem preserves_mirror (g : ℕ) :
    (standardSurface g).orientation.Preserves (standardSurface g).reverse.orientation
      (Surface.standardMirror g) :=
  Surface.reverses_standardMirror g

end Published2.StandardSurfaceTests
