/-
Tests for plane diagrams of unoriented links.
-/
import Canon.Published3.Diagram.UnorientedLinkDiagram
import Canon.Diagram.Projection.Sanity
import Canon.Diagram.UnorientedMoves.Sanity
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# Tests for `Published3.IsUnorientedDiagramOf`

* The oriented notion: a diagram of an oriented link is a diagram of the unoriented link, and a
  diagram of the unoriented link is a diagram of the link with some components reversed and
  renumbered; for knots, of the knot or of its reverse.
* The arrows and the numbers of the curves do not matter, neither in the diagram nor in the link.
* Every link has a diagram, every diagram is a diagram of one unoriented link, and two unoriented
  links are equivalent exactly if their diagrams are related by Reidemeister moves.
* Examples: the round circle and the figure eight are diagrams of the unknot; a diagram of the Hopf
  link is a diagram of the unoriented Hopf link after the reversal of one circle, though not of the
  oriented one; two disjoint circles are not a diagram of the Hopf link, the trefoil diagram is not
  a diagram of the unknot, and its mirror image is not a diagram of the left trefoil.
-/

namespace Published3

open Diagram Diagram.PlaneDiagram
open scoped Manifold ContDiff

variable {n : ℕ} {D D' : PlaneDiagram n}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-! ### The oriented notion -/

/-- A diagram of an oriented link is a diagram of the unoriented link. -/
theorem isUnorientedDiagramOf_of_isDiagramOf (h : D.IsDiagramOf L) : IsUnorientedDiagramOf D L := by
  obtain ⟨L', h1, h2⟩ := h
  exact ⟨L', (Knot.Link.IsotopicB.equivalent h1).unorientedEquivalent, h2⟩

/-- **The arrows are forgotten**: `D` is a diagram of the unoriented link `L` exactly if it is a
diagram of the oriented link that `L` becomes after a renumbering and the reversal of some of its
components. -/
theorem isUnorientedDiagramOf_iff_exists_isDiagramOf :
    IsUnorientedDiagramOf D L ↔
      ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool), D.IsDiagramOf ((L.reindex σ).reorient ε) := by
  constructor
  · rintro ⟨L', ⟨σ, ε, h1⟩, h2⟩
    exact ⟨σ, ε, L', h1, h2⟩
  · rintro ⟨σ, ε, L', h1, h2⟩
    exact ⟨L', ⟨σ, ε, h1⟩, h2⟩

/-- **Knots**: a diagram of the unoriented knot `K` is a diagram of `K` or of its reverse. -/
theorem isUnorientedDiagramOf_iff_of_knot {D : PlaneDiagram 1}
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} :
    IsUnorientedDiagramOf D K ↔ D.IsDiagramOf K ∨ D.IsDiagramOf K.reverse := by
  constructor
  · rintro ⟨L', h1, h2⟩
    rcases Knot.Link.unorientedEquivalent_iff.1 h1 with h | h
    · exact Or.inl ⟨L', h, h2⟩
    · exact Or.inr ⟨L', h, h2⟩
  · rintro (⟨L', h1, h2⟩ | ⟨L', h1, h2⟩)
    · exact ⟨L', Knot.Link.unorientedEquivalent_iff.2 (Or.inl h1), h2⟩
    · exact ⟨L', Knot.Link.unorientedEquivalent_iff.2 (Or.inr h1), h2⟩

/-! ### Independence of the arrows and of the numbers -/

/-- Equivalent unoriented links have the same diagrams. -/
theorem isUnorientedDiagramOf_congr (h : L.UnorientedEquivalent L') :
    IsUnorientedDiagramOf D L ↔ IsUnorientedDiagramOf D L' :=
  ⟨fun ⟨M, h1, h2⟩ => ⟨M, h.symm.trans h1, h2⟩, fun ⟨M, h1, h2⟩ => ⟨M, h.trans h1, h2⟩⟩

/-- The link may be taken with other directions on its components. -/
theorem isUnorientedDiagramOf_link_reorient (ε : Fin n → Bool) :
    IsUnorientedDiagramOf D (L.reorient ε) ↔ IsUnorientedDiagramOf D L :=
  (isUnorientedDiagramOf_congr (Knot.Link.unorientedEquivalent_reorient L ε)).symm

/-- The diagram may be taken with other arrows on its curves. -/
theorem isUnorientedDiagramOf_reorient (h : IsUnorientedDiagramOf D L) (ε : Fin n → Bool) :
    IsUnorientedDiagramOf (D.reorient ε) L := by
  obtain ⟨M, h1, h2⟩ := h
  exact ⟨M.reorient ε, h1.trans (Knot.Link.unorientedEquivalent_reorient M ε), h2.reorient ε⟩

/-- The curves of the diagram may be renumbered. -/
theorem isUnorientedDiagramOf_reindex (h : IsUnorientedDiagramOf D L) (σ : Equiv.Perm (Fin n)) :
    IsUnorientedDiagramOf (D.reindex σ) L := by
  obtain ⟨M, h1, h2⟩ := h
  refine ⟨M.reindex σ, h1.trans ?_, h2.reindex σ⟩
  exact (show M.Equivalent (M.reindex σ) from
    ⟨σ, Knot.Link.IsotopicB.refl _⟩).unorientedEquivalent

/-! ### Existence, uniqueness, and Reidemeister's theorem -/

/-- Every unoriented link in `ℝ³` has a diagram, and every plane diagram is a diagram of an
unoriented link. -/
theorem exists_isUnorientedDiagramOf :
    (∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      ∃ D : PlaneDiagram n, IsUnorientedDiagramOf D L) ∧
    ∀ D : PlaneDiagram n, ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      IsUnorientedDiagramOf D L := by
  refine ⟨fun L => ?_, fun D => ?_⟩
  · obtain ⟨D, hD⟩ := link_exists_isDiagramOf L
    exact ⟨D, isUnorientedDiagramOf_of_isDiagramOf hD⟩
  · obtain ⟨L, hL⟩ := isDiagramOf_exists D
    exact ⟨L, isUnorientedDiagramOf_of_isDiagramOf hL⟩

/-- **Reidemeister's theorem for unoriented links**: two unoriented links are equivalent if and only
if a diagram of one can be transformed into a diagram of the other by isotopies of the plane and
Reidemeister moves. -/
theorem unorientedEquivalent_iff_of_isUnorientedDiagramOf (h : IsUnorientedDiagramOf D L)
    (h' : IsUnorientedDiagramOf D' L') :
    L.UnorientedEquivalent L' ↔ D.UnorientedReidemeisterEquivalent D' := by
  obtain ⟨M, h1, h2⟩ := h
  obtain ⟨M', h1', h2'⟩ := h'
  rw [unorientedReidemeisterEquivalent_iff_unorientedEquivalent h2.isDiagramOf h2'.isDiagramOf]
  exact ⟨fun e => (h1.symm.trans e).trans h1', fun e => (h1.trans e).trans h1'.symm⟩

/-- Two unoriented links with a common diagram are equivalent. -/
theorem unorientedEquivalent_of_isUnorientedDiagramOf (h : IsUnorientedDiagramOf D L)
    (h' : IsUnorientedDiagramOf D L') : L.UnorientedEquivalent L' := by
  obtain ⟨M, h1, h2⟩ := h
  obtain ⟨M', h1', h2'⟩ := h'
  exact (h1.trans (h2.isotopic h2').equivalent.unorientedEquivalent).trans h1'.symm

/-! ### Examples -/

/-- The round circle and the figure eight are diagrams of the unoriented unknot. -/
theorem isUnorientedDiagramOf_unknot :
    IsUnorientedDiagramOf Example.roundPlane Knot.unknot ∧
      IsUnorientedDiagramOf Example.kinkPlane Knot.unknot :=
  ⟨isUnorientedDiagramOf_of_isDiagramOf roundPlane_isDiagramOf_unknot,
    isUnorientedDiagramOf_of_isDiagramOf kinkPlane_isDiagramOf_unknot⟩

/-- **The directions do not matter for an unoriented link**: a diagram of the oriented Hopf link
with its first circle reversed is a diagram of the unoriented Hopf link, though it is not a diagram
of the oriented one. -/
theorem isUnorientedDiagramOf_reorient_hopfLink {D : PlaneDiagram 2}
    (h : D.IsDiagramOf Knot.hopfLink) :
    IsUnorientedDiagramOf (D.reorient ![true, false]) Knot.hopfLink ∧
      ¬ (D.reorient ![true, false]).IsDiagramOf Knot.hopfLink :=
  ⟨isUnorientedDiagramOf_reorient (isUnorientedDiagramOf_of_isDiagramOf h) _,
    not_reorient_isDiagramOf_hopfLink h⟩

/-- **The numbers do not matter**: in a diagram of the Hopf link together with a distant circle, the
distant circle may take the number of one of the linked circles; the result is a diagram of the
same unoriented link, though not of the same numbered link. -/
theorem isUnorientedDiagramOf_reindex_hopfWithCircle {D : PlaneDiagram 3}
    (h : D.IsDiagramOf Knot.hopfWithCircle) :
    IsUnorientedDiagramOf (D.reindex (Equiv.swap 1 2)) Knot.hopfWithCircle ∧
      ¬ (D.reindex (Equiv.swap 1 2)).IsDiagramOf Knot.hopfWithCircle :=
  ⟨isUnorientedDiagramOf_reindex (isUnorientedDiagramOf_of_isDiagramOf h) _,
    not_reindex_isDiagramOf_hopfWithCircle h⟩

/-- Two disjoint circles are not a diagram of the Hopf link, whatever the directions. -/
theorem not_isUnorientedDiagramOf_splitCircles :
    ¬ IsUnorientedDiagramOf (PlaneExample.splitCircles 2) Knot.hopfLink := fun h =>
  Knot.not_unorientedEquivalent_hopfLink_unlink
    (unorientedEquivalent_of_isUnorientedDiagramOf h (isUnorientedDiagramOf_of_isDiagramOf
      (PlaneExample.splitCircles_isDiagramOf_unlink 2)))

/-- The diagram of the trefoil with three crossings is a diagram of the left trefoil and not of the
unknot; its mirror image is a diagram of the right trefoil and not of the left one. -/
theorem isUnorientedDiagramOf_trefoilPlane :
    IsUnorientedDiagramOf Example.trefoilPlane Knot.leftTrefoil ∧
      ¬ IsUnorientedDiagramOf Example.trefoilPlane Knot.unknot ∧
      IsUnorientedDiagramOf Example.trefoilPlane.mirror Knot.rightTrefoil ∧
      ¬ IsUnorientedDiagramOf Example.trefoilPlane.mirror Knot.leftTrefoil := by
  have h1 : IsUnorientedDiagramOf Example.trefoilPlane Knot.leftTrefoil :=
    isUnorientedDiagramOf_of_isDiagramOf
      (isDiagramOf_of_isProjectionOf trefoilPlane_isProjectionOf_leftTrefoil)
  refine ⟨h1, fun h => ?_,
    isUnorientedDiagramOf_of_isDiagramOf mirror_trefoilPlane_isDiagramOf_rightTrefoil.1, fun h => ?_⟩
  · rcases Knot.Link.unorientedEquivalent_iff.1
      (unorientedEquivalent_of_isUnorientedDiagramOf h1 h) with h2 | h2
    · exact Knot.not_isotopic_leftTrefoil_unknot h2
    · exact Knot.not_isotopic_leftTrefoil_unknot (Knot.leftTrefoil_isotopic_reverse.trans h2)
  · exact not_unorientedReidemeisterEquivalent_trefoilPlane_mirror
      ((unorientedEquivalent_iff_of_isUnorientedDiagramOf h1 h).1
        (Knot.Link.UnorientedEquivalent.refl _))

end Published3
