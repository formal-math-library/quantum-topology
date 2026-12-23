/-
The oriented link diagram drawn by a closed diagram of a coloured ribbon graph without coupons.
-/
import Canon.Lemmas.RibbonDiagram.Sweep.DrawnPlanar

/-!
# The link diagram of a closed ribbon graph without coupons

A closed coloured ribbon graph without coupons is a framed oriented link with coloured
components.  A diagram of such a graph (`RibbonDiagramB`) is a picture of the link in the plane,
with the framing parallel to the plane, and this file reads off the picture, which is drawn in
`Canon/RibbonDiagram/LinkPicture.lean`, as a combinatorial link diagram (`Diagram.PD`) with its
orientation and with the colour of every component.  That the crossings and the arcs of the
picture of a closed diagram satisfy Euler's formula for a picture in the plane, as a link diagram
must, is the theorem `RibbonDiagramB.isPlanarPairing_draw_of_ok`.

## Main definitions

* `RibbonDiagramB.linkCode`: the oriented link diagram drawn by a closed diagram without coupons,
  with the colours of its components.
-/

universe v u

open CategoryTheory

namespace RibbonDiagramB

namespace LinkState

variable {C : Type u}

/-- The colour of the strand through the end `d.2` of the crossing `d.1`. -/
def colour (s : LinkState C) (d : Fin s.crossings.length × ZMod 4) : C :=
  quad ((s.crossings.get d.1).1.2.1, (s.crossings.get d.1).2.1.2.1,
    (s.crossings.get d.1).1.2.1, (s.crossings.get d.1).2.1.2.1) d.2

/-- The link diagram of a finished picture in which the arcs join the ends of the crossings in
pairs and cut out as many faces as Euler's formula gives for a picture in the plane, two more
than there are crossings in each connected piece: the crossings in the order in which they were
drawn, the ends of each crossing counterclockwise from the bottom left, two ends joined when the
same arc ends at them, and the circles without crossings that were closed. -/
def diagram (s : LinkState C) (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge) : Diagram.PD where
  numCrossings := s.crossings.length
  edge := s.edge
  edge_edge := h₁
  edge_ne := h₂
  isOver := Diagram.PD.overOfOdd fun c => (s.crossings.get c).2.2.2.2
  isOver_rot := Diagram.PD.overOfOdd_rot _
  loops := s.circles.length
  planar := ⟨hχ⟩

theorem exists_dart (s : LinkState C) (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge) (q : Quotient (s.diagram h₁ h₂ hχ).componentSetoid) :
    ((darts s.crossings.length).find? fun d =>
      decide (Quotient.mk (s.diagram h₁ h₂ hχ).componentSetoid d = q)).isSome := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep q
  exact List.find?_isSome.mpr ⟨d, mem_darts d, by simp⟩

/-- The colour of a component of the link diagram of a finished picture: the colour of the
strand through the first dart, in the list of all darts, that lies on the component, and for a
circle without crossings the colour with which it was closed. -/
def componentColour (s : LinkState C) (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge) : (s.diagram h₁ h₂ hχ).Component → C
  | Sum.inl q =>
    s.colour (((darts s.crossings.length).find? fun d =>
      decide (Quotient.mk (s.diagram h₁ h₂ hχ).componentSetoid d = q)).get
        (s.exists_dart h₁ h₂ hχ q))
  | Sum.inr k => (s.circles.get k).1

/-- The oriented link diagram of a finished picture which is a picture in the plane whenever its
mark `ok` is true, with the colours of its components: the diagram `diagram`, the direction of
every strand, and for every component the colour of its strands.  The value is `none` when the
mark `ok` is false or when the arcs do not join the ends of the crossings in pairs compatibly
with the directions. -/
def toCode (s : LinkState C) (hχ : s.ok = true → Diagram.IsPlanarPairing s.edge) :
    Option (Σ D : Diagram.PD, D.Orientation × (D.Component → C)) :=
  if h : s.ok = true ∧ (∀ d, s.edge (s.edge d) = d) ∧ (∀ d, s.edge d ≠ d) ∧
      ∀ d, s.out (s.edge d) = !s.out d then
    some ⟨s.diagram h.2.1 h.2.2.1 (hχ h.1),
      { out := s.out
        out_edge := h.2.2.2
        out_opp := s.out_opp
        loopDir := fun i => (s.circles.get i).2 }, s.componentColour h.2.1 h.2.2.1 (hχ h.1)⟩
  else none

end LinkState

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The oriented link diagram drawn by a closed diagram `L` of a `C`-coloured ribbon graph
without coupons, that is, of a framed oriented link with coloured components: a combinatorial
link diagram `D`, its orientation, and the colour of every component of `D`.  The diagram `L` is
drawn with its source row at the bottom, and the framing of the link is the one parallel to the
plane of the picture, so that the framing of a component is its self-writhe in `D`.

The crossings of `D` are those of the picture, in the order in which `L` lists them, and the
four darts of a crossing are its ends counterclockwise from the bottom left.  In `crossing X Y`
every strand of `X` crosses over every strand of `Y`, from the bottom left to the top right;
such a crossing is positive when both strands are directed upwards.  In `crossingInv X Y` the
strands of `X` cross over those of `Y` from the bottom right to the top left.  A full twist of
one strand is drawn as a positive curl, with the loop on the right of the strand, and a full
twist of several strands as the curls of the strands followed by the double crossings of the
strands with one another; the opposite full twist is the mirror image.  A strand `(V, +)` is
directed upwards and a strand `(V, -)` downwards, so that the arc of `cup V` is run through
from its right end to its left end, and so is the arc of `cap V`.  The colour of a component is
the colour `V` of the cups and caps on it, read on the first of its darts.  A cap that closes
an arc on itself gives a component without crossings.  The picture of a closed diagram without
coupons is a picture in the plane (`RibbonDiagramB.isPlanarPairing_draw_of_ok`), and the value is
`none` exactly when `L` has a coupon: every closed diagram without coupons draws a link diagram
(`RibbonDiagramB.LinkPicture.linkCode_isSome_iff` in
`Canon/Lemmas/RibbonDiagram/Sweep/Drawn.lean`).

See more: bcgp-non-semisimple-tqft p.7
See more: standard textbooks
Convention: kept to a standard special setting, links in the 3-sphere: ribbon graphs without coupons (the source's reader may assume none), drawn in the plane; `none` exactly with a coupon, its other tests never failing (`linkCode_isSome_iff`); blackboard framing; `(V, +)` upwards; bottom-left over: positive. -/
def linkCode (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) :
    Option (Σ D : Diagram.PD, D.Orientation × (D.Component → C)) :=
  (draw L [] (0, [], fun x => x, [], true)).2.toCode (isPlanarPairing_draw_of_ok L)

end RibbonDiagramB
