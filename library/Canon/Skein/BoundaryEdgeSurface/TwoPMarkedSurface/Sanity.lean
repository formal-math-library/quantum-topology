/-
Tests for the type of 2P-marked surfaces.
-/
import Canon.Skein.BoundaryEdgeSurface.TwoPMarkedSurface
import Canon.Skein.BoundaryEdgeSurface.TwoPMarked.Sanity

/-!
# Tests for the type of 2P-marked surfaces

* A 2P-marked surface is a marked surface that satisfies `Skein.BoundaryEdgeSurface.IsTwoPMarked`,
  and a marked surface underlies one exactly when it is connected, has at least two boundary
  edges and every component of its boundary meets a boundary edge.  A 2P-marked surface is
  connected, has at least two boundary edges and a non-empty boundary.
* The disc with `n` boundary edges is 2P-marked exactly when `n ≥ 2`: the bigon is, the disc
  with one boundary edge is not.
* The annulus with one boundary edge on each boundary circle is 2P-marked; the annulus with two
  boundary edges on the same boundary circle is not, since the other circle is an inner puncture.
-/

namespace Skein.TwoPMarkedSurfaceSanity

open Set Skein.BoundaryEdgeSurface Skein.BoundaryEdgeSurfaceSanity Skein.TwoPMarkedSanity
open scoped Manifold ContDiff

/-! ### Marked surfaces that are 2P-marked -/

section General

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}

/-- The 2P-marked surfaces are the marked surfaces that are 2P-marked. -/
theorem nonempty_twoPMarkedSurface_iff :
    Nonempty (TwoPMarkedSurface S A) ↔ ∃ M : BoundaryEdgeSurface S A, M.IsTwoPMarked :=
  ⟨fun ⟨M⟩ => ⟨M.toBoundaryEdgeSurface, M.isTwoPMarked⟩, fun ⟨M, h⟩ => ⟨⟨M, h⟩⟩⟩

/-- A marked surface is a 2P-marked surface exactly when the three requirements hold: it is
connected, it has at least two boundary edges, and every component of its boundary meets a
boundary edge. -/
theorem exists_toBoundaryEdgeSurface_eq_iff (M : BoundaryEdgeSurface S A) :
    (∃ N : TwoPMarkedSurface S A, N.toBoundaryEdgeSurface = M) ↔
      ConnectedSpace S ∧ 2 ≤ A.ncard ∧ ∀ x ∈ (𝓡∂ 2).boundary S,
        (⋃₀ A ∩ connectedComponentIn ((𝓡∂ 2).boundary S) x).Nonempty := by
  rw [← isTwoPMarked_iff M]
  exact ⟨fun ⟨N, hN⟩ => hN ▸ N.isTwoPMarked, fun h => ⟨⟨M, h⟩, rfl⟩⟩

/-- A 2P-marked surface is connected. -/
theorem connectedSpace (M : TwoPMarkedSurface S A) : ConnectedSpace S :=
  connectedSpace_of_isTwoPMarked M.isTwoPMarked

/-- A 2P-marked surface has at least two boundary edges. -/
theorem two_le_ncard (M : TwoPMarkedSurface S A) : 2 ≤ A.ncard :=
  two_le_ncard_of_isTwoPMarked M.isTwoPMarked

/-- A 2P-marked surface has no inner puncture: every component of its boundary meets a boundary
edge. -/
theorem inter_connectedComponentIn_nonempty (M : TwoPMarkedSurface S A) {x : S}
    (hx : x ∈ (𝓡∂ 2).boundary S) :
    (⋃₀ A ∩ connectedComponentIn ((𝓡∂ 2).boundary S) x).Nonempty :=
  ((isTwoPMarked_iff M.toBoundaryEdgeSurface).1 M.isTwoPMarked).2.2 x hx

/-- A surface with at most one boundary edge is not a 2P-marked surface. -/
theorem isEmpty_of_subsingleton (h : A.Subsingleton) : IsEmpty (TwoPMarkedSurface S A) :=
  ⟨fun M => not_ofEdges_of_subsingleton h M.isTwoPMarked⟩

/-- A surface without boundary is not a 2P-marked surface. -/
theorem isEmpty_of_boundaryless [BoundarylessManifold (𝓡∂ 2) S] :
    IsEmpty (TwoPMarkedSurface S A) :=
  ⟨fun M => not_isTwoPMarked_of_boundaryless M.toBoundaryEdgeSurface M.isTwoPMarked⟩

/-- A marked surface with an inner puncture, a component of the boundary that meets no boundary
edge, is not a 2P-marked surface. -/
theorem isEmpty_of_disjoint {x : S} (hx : x ∈ (𝓡∂ 2).boundary S)
    (hd : Disjoint (⋃₀ A) (connectedComponentIn ((𝓡∂ 2).boundary S) x)) :
    IsEmpty (TwoPMarkedSurface S A) :=
  ⟨fun M => not_isTwoPMarked_of_disjoint M.toBoundaryEdgeSurface hx hd M.isTwoPMarked⟩

end General

/-! ### Discs and annuli -/

section Examples

open Manifold MarkedDisc Surface.CutExamples

/-- The disc with `n` boundary edges is a 2P-marked surface exactly when `n ≥ 2`. -/
theorem nonempty_disc_iff (n : ℕ) :
    Nonempty (TwoPMarkedSurface (ClosedBall 2) (discEdge '' Iio n)) ↔ 2 ≤ n := by
  rw [nonempty_twoPMarkedSurface_iff]
  obtain ⟨M⟩ := nonempty_disc n
  exact ⟨fun ⟨N, hN⟩ => (isTwoPMarked_disc_image_iff n N).1 hN,
    fun h => ⟨M, (isTwoPMarked_disc_image_iff n M).2 h⟩⟩

/-- The bigon, the disc with two boundary edges, is a 2P-marked surface. -/
theorem nonempty_bigon :
    Nonempty (TwoPMarkedSurface (ClosedBall 2) {discEdge 0, discEdge 1}) :=
  nonempty_twoPMarkedSurface_iff.2 exists_isTwoPMarked_bigon

/-- The disc with one boundary edge is not a 2P-marked surface. -/
theorem isEmpty_monogon : IsEmpty (TwoPMarkedSurface (ClosedBall 2) {discEdge 0}) :=
  isEmpty_of_subsingleton subsingleton_singleton

/-- The annulus with one boundary edge on each of its two boundary circles is a 2P-marked
surface; its boundary is not connected. -/
theorem nonempty_annulus :
    ¬ IsPreconnected ((𝓡∂ 2).boundary Annulus) ∧
      Nonempty (TwoPMarkedSurface Annulus {annulusEdge 0 1, annulusTopEdge 0 1}) :=
  ⟨exists_isTwoPMarked_annulus.1, nonempty_twoPMarkedSurface_iff.2 exists_isTwoPMarked_annulus.2.2⟩

/-- The punctured bigon, the annulus with two boundary edges on one of its boundary circles, is
connected and has two boundary edges, but it is not a 2P-marked surface: its other boundary
circle is an inner puncture. -/
theorem isEmpty_puncturedBigon :
    ConnectedSpace Annulus ∧
      ({annulusEdge 0 1, annulusEdge 2 3} : Set (Set Annulus)).ncard = 2 ∧
      Nonempty (BoundaryEdgeSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) ∧
      IsEmpty (TwoPMarkedSurface Annulus {annulusEdge 0 1, annulusEdge 2 3}) := by
  refine ⟨connectedSpace_annulus, exists_not_isTwoPMarked_puncturedBigon.2.1,
    nonempty_annulus_pair, ⟨fun M => not_ofEdges_annulus ?_ M.isTwoPMarked⟩⟩
  rintro a (rfl | rfl)
  · exact ⟨0, 1, zero_le_one, rfl⟩
  · exact ⟨2, 3, by norm_num, rfl⟩

end Examples

end Skein.TwoPMarkedSurfaceSanity
