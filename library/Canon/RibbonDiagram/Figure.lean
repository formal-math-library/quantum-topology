/-
The drawing of a diagram of a coloured ribbon graph in the cube.
-/
import Canon.RibbonDiagram.Basic
import Canon.RibbonGraph.Monoidal

/-!
# The drawing of a diagram of a coloured ribbon graph

A diagram of a coloured ribbon graph (`RibbonDiagramB`) is an expression in elementary graphs.
This file draws such an expression in the cube `[0, 1]² × [0, 1]` of the ribbon diagrams over
the square (`RibbonGraphB.Diagram`): the row of signed colours at the source becomes a set of
framed points on the bottom face, the row at the target a set of framed points on the top
face, and the expression becomes a figure in the cube, by recursion: composition is stacking,
juxtaposition is the juxtaposition of two copies of the square, and every elementary graph has
a fixed figure.

## Main definitions

* `RibbonDiagramB.boundary X`: the framed points of a face of the cube for a row `X`.
* `RibbonDiagramB.figure T`: the figure in the cube drawn by the diagram `T`.

All the points of `RibbonDiagramB.boundary X` lie on the line of first coordinate `1 / 2` and are
framed by the first coordinate direction; the row is read along the second coordinate.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB

noncomputable section

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The boundary with one point, at the centre of the square, framed by the first coordinate
direction, with the colour and the direction of the signed colour `a`. -/
def point (a : C × Bool) : Boundary C where
  pts := {((1 / 2, 1 / 2), (1, 0), a.1, a.2)}
  finite := finite_singleton _
  mem_openSquare := by
    rintro _ rfl
    simp only [openSquare, mem_prod, mem_Ioo]
    norm_num
  framing_ne_zero := by
    rintro _ rfl
    simp
  position_injective := by
    rintro _ rfl _ rfl -
    rfl

/-- The framed points of a face of the cube for a bracketed row of signed colours: one point at
the centre of the square for a single signed colour, no point for the empty row, and for a
juxtaposition of two rows the points of the first row, moved into the half `y < 1 / 2` of the
square, together with the points of the second row, moved into the half `y > 1 / 2`. -/
def boundary : FreeMonoidalCategory (C × Bool) → Boundary C
  | FreeMonoidalCategory.of a => point a
  | FreeMonoidalCategory.unit => Boundary.empty
  | FreeMonoidalCategory.tensor X Y => (boundary X).tensor (boundary Y)

/-- The signed colours of a bracketed row, from the first to the last. -/
def ends : FreeMonoidalCategory (C × Bool) → List (C × Bool)
  | FreeMonoidalCategory.of a => [a]
  | FreeMonoidalCategory.unit => []
  | FreeMonoidalCategory.tensor X Y => ends X ++ ends Y

/-- The places of the entries of a bracketed row, from the first to the last: the affine maps of
the square that carry its centre to the points of `RibbonDiagramB.boundary`. -/
def places : FreeMonoidalCategory (C × Bool) → List Block
  | FreeMonoidalCategory.of _ => [Block.one]
  | FreeMonoidalCategory.unit => []
  | FreeMonoidalCategory.tensor X Y =>
    (places X).map Block.lHalf.comp ++ (places Y).map Block.rHalf.comp

/-- The objects attached to the entries of a bracketed row, from the first to the last. -/
def endObjs : FreeMonoidalCategory (C × Bool) → List C
  | FreeMonoidalCategory.of a => [signedObj a]
  | FreeMonoidalCategory.unit => []
  | FreeMonoidalCategory.tensor X Y => endObjs X ++ endObjs Y

/-- The product of a concatenation of two lists of objects, bracketed to the right, is the
tensor product of the products of the two lists. -/
def tensorListAppend : ∀ l m : List C, tensorList (l ++ m) ≅ tensorList l ⊗ tensorList m
  | [], m => (λ_ (tensorList m)).symm
  | [a], [] => (ρ_ a).symm
  | [a], b :: m => Iso.refl (a ⊗ tensorList (b :: m))
  | a :: b :: l, m =>
    whiskerLeftIso a (tensorListAppend (b :: l) m) ≪≫ (α_ a (tensorList (b :: l)) (tensorList m)).symm

/-- The rebracketing of a row: the product of the objects attached to its entries, bracketed to
the right, is isomorphic to the object attached to the row. -/
def rowIso : ∀ X : FreeMonoidalCategory (C × Bool), tensorList (endObjs X) ≅ obj X
  | FreeMonoidalCategory.of a => Iso.refl (signedObj a)
  | FreeMonoidalCategory.unit => Iso.refl (𝟙_ C)
  | FreeMonoidalCategory.tensor X Y =>
    tensorListAppend (endObjs X) (endObjs Y) ≪≫ (rowIso X ⊗ᵢ rowIso Y)

/-- The leg of a coupon over the point of second coordinate `y` of a face: the curve in the
plane of first coordinate `1 / 2` that joins, for `top = false`, the point over `y` on the
bottom face to the point of the bottom base of the coupon with second coordinate
`1 / 4 + y / 2`, at the height `1 / 3`, and for `top = true` the point of the top base of the
coupon with that second coordinate, at the height `2 / 3`, to the point over `y` on the top
face.  It is vertical near both ends. -/
def leg (top : Bool) (y s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2,
    y + (if top then 1 - smoothStep (1 / 3) (2 / 3) s else smoothStep (1 / 3) (2 / 3) s) *
      (1 / 4 - y / 2),
    (if top then 2 / 3 else 0) + s / 3)

/-- The figure of the leg of a coupon at the place `m`, for the signed colour `a`: the ribbon
along `RibbonDiagramB.leg` over the point of the place, framed by the first coordinate
direction, of the colour of `a`, and directed upwards when the sign of `a` is `+` and downwards
when it is `-`. -/
def legFigure (top : Bool) (m : Block) (a : C × Bool) : Figure C :=
  ({z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (leg top (m.app (1 / 2, 1 / 2)).2 s,
      (x * outward a.2) • deriv (leg top (m.app (1 / 2, 1 / 2)).2) s,
      b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • deriv (leg top (m.app (1 / 2, 1 / 2)).2) s, a.1)}, ∅)

/-- The square of a coupon: it lies in the plane of first coordinate `1 / 2`, facing the side of
large first coordinate, between the second coordinates `1 / 4` and `3 / 4` and between the
heights `1 / 3` and `2 / 3`. -/
def square (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 4 + q.1 / 2, 1 / 3 + q.2 / 3)

/-- The figure in the cube drawn by a diagram of a `C`-coloured ribbon graph, by recursion on
the expression.  The source row `X` is drawn on the bottom face and the target row `Y` on the
top face, as the points of `RibbonDiagramB.boundary`; the row is read in the direction of the
second coordinate, and the picture is seen from the side of large first coordinate.

* `id X`: the vertical ribbons over the points of `X`.
* `comp f g`: the figure of `f` retracted to the lower half of the cube and the figure of `g`
  retracted to the upper half.
* `tensor f g`: the figure of `f` retracted into the half `y < 1 / 2` of the cube and the
  figure of `g` retracted into the half `y > 1 / 2`.
* `struct s`: the vertical ribbons over the points of `X`, each sliding straight to its place
  in `Y`.
* `crossing X Y`: the ribbons of `X` cross from the half `y < 1 / 2` to the half `y > 1 / 2`
  in front of the ribbons of `Y`, which cross the other way; `crossingInv X Y`: the ribbons of
  `X` cross from the half `y > 1 / 2` to the half `y < 1 / 2`, again in front of those of `Y`.
* `twist X`: the ribbons of `X` make one full turn, from the first coordinate direction
  towards the second; `twistInv X`: one full turn the other way.
* `cup V`, `cap V`: an arc in the plane of first coordinate `1 / 2`, with both ends on the top
  face, respectively on the bottom face.
* `coupon X Y f`: the square `RibbonDiagramB.square`, with a leg from every point of `X` to its
  bottom base and from its top base to every point of `Y`, coloured by `f` composed with the
  rebracketings of the two rows.

All ribbons are directed upwards at the ends of sign `+` and downwards at the ends of sign
`-`, and away from crossings and twists they are framed by the first coordinate direction.

See more: cooke-excision-skein-categories p.5
See more: cooke-excision-skein-categories p.6
See more: bcgp-non-semisimple-tqft p.7
Convention: a figure in the cube: ribbon points with tangent, framing, colour, and coloured coupons; sign `true` points up; rows along the second coordinate, seen from large first coordinate; `crossing X Y`: `X` in front; `twist` right-handed; arcs: `cup`, `cap` only, the other two directions being composites. -/
def figure : {X Y : FreeMonoidalCategory (C × Bool)} → RibbonDiagramB C X Y → Figure C
  | X, _, RibbonDiagramB.id _ => (boundary X).cylinder
  | _, _, RibbonDiagramB.comp f g =>
    (figure f).map (squeeze false) ⊔ (figure g).map (squeeze true)
  | _, _, RibbonDiagramB.tensor f g =>
    (figure f).map (Block.tube fun _ => Block.lHalf) ⊔
      (figure g).map (Block.tube fun _ => Block.rHalf)
  | X, Y, RibbonDiagramB.struct _ =>
    ⨆ z ∈ ((places X).zip (places Y)).zip (ends X),
      (point z.2).tubeFigure (Block.slide z.1.1 z.1.2)
  | _, _, RibbonDiagramB.crossing X Y => (boundary X).braidFigure (boundary Y)
  | _, _, RibbonDiagramB.crossingInv X Y =>
    (boundary Y).tubeFigure (Block.cross Block.back Block.lHalf Block.rHalf) ⊔
      (boundary X).tubeFigure (Block.cross Block.front Block.rHalf Block.lHalf)
  | X, _, RibbonDiagramB.twist _ => (boundary X).tubeFigure Block.fullTurn
  | X, _, RibbonDiagramB.twistInv _ => (boundary X).tubeFigure fun t => Block.fullTurn (1 - t)
  | _, _, RibbonDiagramB.cup V => Boundary.arcsFigure true 0 (point (V, true))
  | _, _, RibbonDiagramB.cap V => Boundary.arcsFigure false 0 (point (V, true))
  | X, Y, RibbonDiagramB.coupon _ _ f =>
    (⨆ z ∈ (places X).zip (ends X), legFigure false z.1 z.2) ⊔
      (⨆ z ∈ (places Y).zip (ends Y), legFigure true z.1 z.2) ⊔
      (∅, {(unitSquare.domRestrict square, Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))})

end RibbonDiagramB
