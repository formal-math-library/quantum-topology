/-
Boundary ordered tangle diagrams.
-/
import Canon.Skein.TangleDiagram

/-!
# Boundary ordered tangle diagrams

A tangle of a thickened surface with boundary is drawn on the surface by its diagram.  The
diagram shows which strand is the upper one at every crossing, but not which of two ends on one
boundary edge is the higher one: for this the boundary points of the diagram on every boundary
edge are put in a total order, and the diagram is then called boundary ordered.

A diagram is presented by a tangle in diagram position over it
(`Skein.StatedTangle.IsInDiagramPosition`) together with the orders of its boundary points, and
two presentations have the same diagram when a change of the heights that keeps their order on
every vertical line carries one tangle onto the other, the orders being the same.  A boundary
ordered diagram is a class of presentations for this relation: it keeps the curves, the upper
strand at every double point and the orders, and forgets the heights.  Two boundary ordered
diagrams are isotopic when an ambient isotopy of the surface carries one to the other.

## Main definitions

* `Skein.StatedTangle.edgePoints T b`: the points of the diagram of `T` on the boundary edge `b`.
* `Skein.BoundaryOrderedDiagram.Presentation I S`: a tangle in diagram position with a total
  order of its boundary points on every boundary edge; its parts are
  `Skein.BoundaryOrderedDiagram.Presentation.tangle` and
  `Skein.BoundaryOrderedDiagram.Presentation.le`.
* `Skein.BoundaryOrderedDiagram.Presentation.HasSameDiagram P P'`: the presentations `P` and
  `P'` have the same diagram.
* `Skein.BoundaryOrderedDiagram I S`: the type of boundary ordered tangle diagrams of `S`.
* `Skein.BoundaryOrderedDiagram.Presentation.diagram P`: the diagram that `P` presents.
* `Skein.BoundaryOrderedDiagram.IsIsotopic D D'`: the boundary ordered diagrams `D` and `D'`
  are isotopic.

## Main statements

* `Skein.BoundaryOrderedDiagram.Presentation.HasSameDiagram.refl`, `.symm`, `.trans`: having the
  same diagram is an equivalence relation.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The points on the boundary edge `b` of the diagram of the tangle `T` of the surface `S`: the
boundary points of `S` that lie on `b` and under a point of the bands of `T`.  The boundary edges
of `S` are the connected components of its boundary. -/
def StatedTangle.edgePoints {L : Type*} (T : StatedTangle I (I.boundary S) L)
    (b : ConnectedComponents (I.boundary S)) : Set (I.boundary S) :=
  {z | (z : S) ∈ Prod.fst '' T.1.1 ∧ ConnectedComponents.mk z = b}

variable (I S) in
/-- A *presentation* of a boundary ordered tangle diagram of the smooth surface `S`: a tangle
over the diagram, together with a total order on the set of the points of the diagram on `b`,
for every boundary edge `b` of `S`.  It is a pair of

* a vertically framed tangle without states, that is, a boundary tangle of the thickened
  surface `S × ℝ` that stands in diagram position (`Skein.StatedTangle.IsInDiagramPosition`), so
  that its projection to `S` is an immersion whose only singular points are finitely many
  transversal double points away from the boundary of `S`;
* for every boundary edge `b` of `S`, a connected component of its boundary, a relation on the
  points of the diagram on `b`, the boundary points on `b` under the tangle
  (`Skein.StatedTangle.edgePoints`), that is a total order.  It is any total order: it is chosen
  freely, and the heights of the ends of the tangle play no part. -/
abbrev BoundaryOrderedDiagram.Presentation [IsManifold I ∞ S] : Type _ :=
  Σ T : {T : StatedTangle I (I.boundary S) Unit // T.IsInDiagramPosition},
    {le : ∀ b : ConnectedComponents (I.boundary S), T.1.edgePoints b → T.1.edgePoints b → Prop //
      ∀ b, IsLinearOrder (T.1.edgePoints b) (le b)}

variable [IsManifold I ∞ S]

namespace BoundaryOrderedDiagram.Presentation

/-- The vertically framed tangle of a presentation. -/
def tangle (P : Presentation I S) : StatedTangle I (I.boundary S) Unit :=
  P.1.1

/-- The tangle of a presentation stands in diagram position: its bands are vertical and its
projection to the surface is an immersion with finitely many transversal double points, none on
the boundary. -/
theorem isInDiagramPosition (P : Presentation I S) : P.tangle.IsInDiagramPosition :=
  P.1.2

/-- The order of a presentation on the points of the diagram on the boundary edge `b`:
`P.le b x y` says that `x` comes before `y` in this order, or is equal to `y`. -/
def le (P : Presentation I S) (b : ConnectedComponents (I.boundary S)) :
    P.tangle.edgePoints b → P.tangle.edgePoints b → Prop :=
  P.2.1 b

/-- On every boundary edge the order of a presentation is a total order of the points of the
diagram on the edge: it is reflexive, transitive and antisymmetric, and any two points are
comparable. -/
theorem isLinearOrder (P : Presentation I S) (b : ConnectedComponents (I.boundary S)) :
    IsLinearOrder (P.tangle.edgePoints b) (P.le b) :=
  P.2.2 b

/-- The presentations `P` and `P'` *have the same diagram*: a homeomorphism `Φ` of the thickened
surface `S × ℝ` that maps every vertical line to itself and is increasing on it carries the bands
of the tangle of `P` onto the bands of the tangle of `P'`, and the two orders agree.

Such a map changes the heights and nothing else.  So the two tangles have the same projection
to `S`, with the same double points and the same boundary points, over every double point the
upper strand of the first is carried to the upper strand of the second, and two boundary points
on one boundary edge come in the same order for `P` and for `P'`. -/
def HasSameDiagram (P P' : Presentation I S) : Prop :=
  ∃ Φ : S × ℝ ≃ₜ S × ℝ, (∀ x z, (Φ (x, z)).1 = x) ∧ (∀ x, StrictMono fun z => (Φ (x, z)).2) ∧
    Φ '' P.tangle.1.1 = P'.tangle.1.1 ∧
    ∀ b (x y : P.tangle.edgePoints b) (x' y' : P'.tangle.edgePoints b),
      x'.1 = x.1 → y'.1 = y.1 → (P.le b x y ↔ P'.le b x' y')

/-- Every presentation has the same diagram as itself. -/
theorem HasSameDiagram.refl (P : Presentation I S) : P.HasSameDiagram P := by
  refine ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ => strictMono_id, image_id _, ?_⟩
  intro b x y x' y' ex ey
  rw [Subtype.ext ex, Subtype.ext ey]

variable {P P' P'' : Presentation I S}

/-- Two presentations with the same diagram have the same curves: the projections of their
tangles to the surface are equal. -/
theorem HasSameDiagram.image_fst_eq (h : P.HasSameDiagram P') :
    Prod.fst '' P.tangle.1.1 = Prod.fst '' P'.tangle.1.1 := by
  obtain ⟨Φ, hΦ, -, himg, -⟩ := h
  rw [← himg, image_image]
  exact image_congr fun p _ => (hΦ p.1 p.2).symm

/-- Two presentations with the same diagram have the same points on every boundary edge. -/
theorem HasSameDiagram.edgePoints_eq (h : P.HasSameDiagram P')
    (b : ConnectedComponents (I.boundary S)) :
    P.tangle.edgePoints b = P'.tangle.edgePoints b := by
  unfold StatedTangle.edgePoints
  rw [h.image_fst_eq]

/-- Having the same diagram is a symmetric relation. -/
theorem HasSameDiagram.symm (h : P.HasSameDiagram P') : P'.HasSameDiagram P := by
  obtain ⟨Φ, hΦ, hmono, himg, hord⟩ := h
  have hfst : ∀ x z, (Φ.symm (x, z)).1 = x := fun x z => by
    have h₁ := hΦ (Φ.symm (x, z)).1 (Φ.symm (x, z)).2
    rw [Φ.apply_symm_apply] at h₁
    exact h₁.symm
  refine ⟨Φ.symm, hfst, fun x z z' hz => ?_, ?_, fun b x' y' x y ex ey =>
    (hord b x y x' y' ex.symm ey.symm).symm⟩
  · by_contra hlt
    have hle := (hmono x).monotone (not_lt.1 hlt)
    have e : ∀ w, Φ (x, (Φ.symm (x, w)).2) = (x, w) := fun w => by
      have : (x, (Φ.symm (x, w)).2) = Φ.symm (x, w) := Prod.ext (hfst x w).symm rfl
      rw [this, Φ.apply_symm_apply]
    simp only [e] at hle
    exact absurd hz (not_lt.2 hle)
  · rw [← himg, image_image]
    simp

/-- Having the same diagram is a transitive relation. -/
theorem HasSameDiagram.trans (h : P.HasSameDiagram P') (h' : P'.HasSameDiagram P'') :
    P.HasSameDiagram P'' := by
  have hedge := h.edgePoints_eq
  obtain ⟨Φ, hΦ, hmono, himg, hord⟩ := h
  obtain ⟨Φ', hΦ', hmono', himg', hord'⟩ := h'
  have e : ∀ x z, Φ (x, z) = (x, (Φ (x, z)).2) := fun x z => Prod.ext (hΦ x z) rfl
  refine ⟨Φ.trans Φ', fun x z => ?_, fun x z z' hz => ?_, ?_, fun b x y x'' y'' ex ey => ?_⟩
  · change (Φ' (Φ (x, z))).1 = x
    rw [e x z, hΦ']
  · change (Φ' (Φ (x, z))).2 < (Φ' (Φ (x, z'))).2
    rw [e x z, e x z']
    exact hmono' x (hmono x hz)
  · change (Φ' ∘ Φ) '' P.tangle.1.1 = P''.tangle.1.1
    rw [image_comp, himg, himg']
  · have hx : x.1 ∈ P'.tangle.edgePoints b := hedge b ▸ x.2
    have hy : y.1 ∈ P'.tangle.edgePoints b := hedge b ▸ y.2
    exact (hord b x y ⟨x.1, hx⟩ ⟨y.1, hy⟩ rfl rfl).trans
      (hord' b ⟨x.1, hx⟩ ⟨y.1, hy⟩ x'' y'' ex ey)

variable (I S) in
/-- The equivalence relation on the presentations of boundary ordered tangle diagrams of `S`:
two presentations are equivalent when they have the same diagram. -/
def setoid : Setoid (Presentation I S) :=
  ⟨HasSameDiagram, HasSameDiagram.refl, HasSameDiagram.symm, HasSameDiagram.trans⟩

end BoundaryOrderedDiagram.Presentation

variable (I S) in
/-- A *boundary ordered tangle diagram* of the smooth surface `S`: a tangle diagram `D` of `S`
together with a total order on the set of the points of `D` on `b`, for every boundary edge `b`
of `S`.

A tangle diagram is the projection to `S` of a vertically framed tangle of the thickened
surface `S × ℝ` in general position, recorded with the strand that crosses over at every double
point.  It is given here as the class of the tangles over it: a boundary ordered diagram is a
class of presentations (`Skein.BoundaryOrderedDiagram.Presentation`), a tangle in diagram
position with a total order of the boundary points of its projection on every boundary edge,
and two presentations give the same diagram exactly when a change of the heights that is
increasing on every vertical line carries one tangle onto the other and the orders agree
(`Skein.BoundaryOrderedDiagram.Presentation.HasSameDiagram`).  So a boundary ordered diagram
has its curves, its double points with the upper strand at each of them, and its boundary
points on every boundary edge with their order, and it has no heights.

See more: le-triangular p.5
See more: le-triangular p.6
See more: le-triangular p.5
See more: le-triangular p.6
Convention: a diagram is the class of the vertically framed tangles in general position over it (higher strand above) under changes of the heights that keep their order on every vertical line; the order of the boundary points is a free datum; S is any smooth manifold with boundary. -/
def BoundaryOrderedDiagram : Type _ :=
  Quotient (BoundaryOrderedDiagram.Presentation.setoid I S)

/-- The boundary ordered tangle diagram that the presentation `P` presents: the projection of
the tangle of `P` with its upper strands, and the orders of `P`. -/
def BoundaryOrderedDiagram.Presentation.diagram (P : BoundaryOrderedDiagram.Presentation I S) :
    BoundaryOrderedDiagram I S :=
  Quotient.mk _ P

/-- An ambient isotopy of the surface `S` carries the presentation `P` to the presentation
`P'`.

* The isotopy is a homeomorphism `h` of `[0, 1] × S` that preserves the time, the first
  coordinate: `h (t, x) = (t, h_t x)`.  So the stages `h_t` are homeomorphisms of `S` that
  depend continuously on the time, as do their inverses.  The stage `h₀` is the identity, and
  every stage carries the boundary of `S` onto itself.
* The last stage `h₁` carries the diagram of `P` to the diagram of `P'`: some homeomorphism `Φ`
  of `S × ℝ` that lies over `h₁` and is increasing on every vertical line carries the bands of
  the tangle of `P` onto the bands of the tangle of `P'`.  So `h₁` carries the curves of the
  first diagram onto the curves of the second and the upper strand at a double point to the
  upper strand, while the heights of the two tangles are compared only through their order on
  the vertical lines.
* The last stage carries the order of `P` to the order of `P'`: if it sends the points `x` and
  `y` of the first diagram on the boundary edge `b` to the points `x'` and `y'` of the second,
  which lie on `b` again, then `x` comes before `y` exactly when `x'` comes before `y'`. -/
def BoundaryOrderedDiagram.Presentation.IsIsotopic
    (P P' : BoundaryOrderedDiagram.Presentation I S) : Prop :=
  ∃ (h : unitInterval × S ≃ₜ unitInterval × S) (Φ : S × ℝ ≃ₜ S × ℝ),
    (∀ t x, (h (t, x)).1 = t) ∧ (∀ x, (h (0, x)).2 = x) ∧
    (∀ t x, (h (t, x)).2 ∈ I.boundary S ↔ x ∈ I.boundary S) ∧
    (∀ x z, (Φ (x, z)).1 = (h (1, x)).2) ∧ (∀ x, StrictMono fun z => (Φ (x, z)).2) ∧
    Φ '' P.tangle.1.1 = P'.tangle.1.1 ∧
    ∀ b (x y : P.tangle.edgePoints b) (x' y' : P'.tangle.edgePoints b),
      x'.1.1 = (h (1, x.1.1)).2 → y'.1.1 = (h (1, y.1.1)).2 → (P.le b x y ↔ P'.le b x' y')

/-- The boundary ordered tangle diagrams `D` and `D'` of the surface `S` are *isotopic*: an
ambient isotopy of `S` carries `D` to `D'`.  That is, `D` and `D'` have presentations of which
an ambient isotopy of `S` carries the first to the second
(`Skein.BoundaryOrderedDiagram.Presentation.IsIsotopic`): its last stage carries the curves of
`D` onto the curves of `D'`, the upper strand at every double point to the upper strand, and the
order of the points of `D` on every boundary edge to the order of the points of `D'` on the same
edge.  The constant isotopy carries a presentation to every presentation of the same diagram, so
that it does not matter which presentations are taken. -/
def BoundaryOrderedDiagram.IsIsotopic (D D' : BoundaryOrderedDiagram I S) : Prop :=
  ∃ P P' : BoundaryOrderedDiagram.Presentation I S,
    P.diagram = D ∧ P'.diagram = D' ∧ P.IsIsotopic P'

end Skein
