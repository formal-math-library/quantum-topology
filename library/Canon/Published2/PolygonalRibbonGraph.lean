import Canon.RibbonDiagram.Basic
import Canon.RibbonGraph.Diagram

/-!
# Polygonal ribbon graphs

A coloured ribbon graph in the slab `ℝ² × [0, 1]` is polygonal when its strands are polygons. It
is given by a finite pattern, which says how segments, coupons and ends are joined, and by the
places of these pieces in space.

Space is looked at from the side of large first coordinate: the second coordinate runs from left to
right and the third, the height, from below to above.

## Main definitions

* `Published2.PolygonalRibbonGraph`: patterns of polygonal ribbon graphs.
* `Published2.PolygonalRibbonGraph.Layout`: places in space for the pieces of a pattern.
* `Published2.PolygonalRibbonGraph.Layout.IsEmbedded`: the layout is a ribbon graph in the slab.
-/

open CategoryTheory RibbonGraphB Set

universe v u

namespace Published2

namespace PolygonalRibbonGraph

/-- The horizontal sides along which strands of a ribbon graph with `n` coupons are attached: the
two faces of the slab and the two bases of each coupon. -/
abbrev Side (n : ℕ) : Type := Bool ⊕ Fin n × Bool

/-- The top face of the slab if `top` is true, its bottom face otherwise. -/
@[match_pattern]
abbrev Side.face {n : ℕ} (top : Bool) : Side n := .inl top

/-- The top base of the coupon `c` if `top` is true, its bottom base otherwise. -/
@[match_pattern]
abbrev Side.base {n : ℕ} (c : Fin n) (top : Bool) : Side n := .inr (c, top)

/-- Whether strands lie above the side to which they are attached: they stand on the bottom face of
the slab and on the top base of a coupon, and hang from the top face and from a bottom base. -/
def Side.above {n : ℕ} : Side n → Bool
  | .face top => !top
  | .base _ top => top

/-- The points at which strands are attached, when `row s` lists the colours and the directions of
the strands at the side `s` from left to right; the direction is `true` for upwards. -/
abbrev Place {C : Type u} {n : ℕ} (row : Side n → List (C × Bool)) : Type :=
  Σ s, Fin (row s).length

/-- The strand attached at the place `p` starts there: it is directed away from the side. -/
def Place.IsStart {C : Type u} {n : ℕ} {row : Side n → List (C × Bool)} (p : Place row) : Prop :=
  ((row p.1).get p.2).2 = p.1.above

end PolygonalRibbonGraph

open PolygonalRibbonGraph

/-- A **polygonal ribbon graph**, coloured by the category `C`, as a combinatorial pattern:
finitely many coupons and finitely many directed segments, which follow each other at corners and
form strands between the bases of coupons and the two faces of a slab. At each corner one segment
ends and one starts, and at each place of a side there is one end of a segment. The segments of a
strand have the same colour, and each coupon is coloured by a morphism from the product of the
strands on its bottom base to that of the strands on its top base.

See more: standard textbooks
See more: cooke-excision-skein-categories p.4
Convention: rows are read from left to right; a strand directed upwards stands for its colour in the source or the target of a coupon, and one directed downwards for the right dual; closed strands are allowed. -/
structure PolygonalRibbonGraph (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] where
  /-- The number of coupons. -/
  coupons : ℕ
  /-- The colours and directions of the strands at a side. -/
  row : Side coupons → List (C × Bool)
  /-- The colour of a coupon. -/
  label (c : Fin coupons) : tensorList ((row (.base c false)).map RibbonDiagramB.signedObj) ⟶
    tensorList ((row (.base c true)).map RibbonDiagramB.signedObj)
  /-- The number of corners. -/
  corners : ℕ
  /-- The number of segments. -/
  segments : ℕ
  /-- The colour of a segment. -/
  colour : Fin segments → C
  /-- The point where a segment starts. -/
  tail : Fin segments ≃ Fin corners ⊕ {p : Place row // p.IsStart}
  /-- The point where a segment ends. -/
  head : Fin segments ≃ Fin corners ⊕ {p : Place row // ¬ p.IsStart}
  colour_tail : ∀ s p, tail s = .inr p → colour s = ((row p.1.1).get p.1.2).1
  colour_head : ∀ s p, head s = .inr p → colour s = ((row p.1.1).get p.1.2).1
  colour_corner : ∀ s s' v, head s = .inl v → tail s' = .inl v → colour s = colour s'

namespace PolygonalRibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A map of a polygonal ribbon graph into space, given by the places of its pieces. A coupon is the
flat rectangle between two opposite vertices, a segment joins the places of its ends, and the
framing is given at the corners.

See more: cooke-excision-skein-categories p.5
Convention: the map need not be an embedding; it is one, with the image in the slab, when `IsEmbedded` holds. -/
structure Layout (Γ : PolygonalRibbonGraph C) where
  /-- The corners. -/
  corner : Fin Γ.corners → ℝ × ℝ × ℝ
  /-- The framing vectors at the corners. -/
  normal : Fin Γ.corners → ℝ × ℝ × ℝ
  /-- The points at which strands are attached. -/
  place : Place Γ.row → ℝ × ℝ × ℝ
  /-- The lower left vertex of a coupon. -/
  lower : Fin Γ.coupons → ℝ × ℝ × ℝ
  /-- The upper right vertex of a coupon. -/
  upper : Fin Γ.coupons → ℝ × ℝ × ℝ

namespace Layout

variable {Γ : PolygonalRibbonGraph C} (L : Layout Γ)

/-- The points of a side: a horizontal face of the slab, or the open lower or upper edge of a
coupon. -/
def side : Side Γ.coupons → Set (ℝ × ℝ × ℝ)
  | .face top => {q | q.2.2 = level top}
  | .base c top => {q | q.1 = (L.lower c).1 ∧ q.2.1 ∈ Ioo (L.lower c).2.1 (L.upper c).2.1 ∧
      q.2.2 = if top then (L.upper c).2.2 else (L.lower c).2.2}

/-- The point where a segment starts, and the framing vector there: at a side it points towards the
viewer. -/
def start (s : Fin Γ.segments) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (Γ.tail s).elim (fun v => (L.corner v, L.normal v)) fun p => (L.place p, (1, 0, 0))

/-- The point where a segment ends, and the framing vector there. -/
def stop (s : Fin Γ.segments) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (Γ.head s).elim (fun v => (L.corner v, L.normal v)) fun p => (L.place p, (1, 0, 0))

/-- The pieces of a polygonal ribbon graph form an **embedded ribbon graph** in the slab
`ℝ² × [0, 1]`: the coupons are upright rectangles, the strands are polygons which meet neither
each other nor themselves and meet the coupons and the faces only in the places where they are
attached, in the order of the rows and vertically, and the framing, which is linear on each segment,
is nowhere tangent.

See more: standard textbooks
See more: cooke-excision-skein-categories p.5 -/
structure IsEmbedded : Prop where
  /-- The coupons are rectangles in the open slab, and their front side is turned to the viewer. -/
  coupon : ∀ c, (L.lower c).1 = (L.upper c).1 ∧ (L.lower c).2.1 < (L.upper c).2.1 ∧
    0 < (L.lower c).2.2 ∧ (L.lower c).2.2 < (L.upper c).2.2 ∧ (L.upper c).2.2 < 1
  /-- The corners lie in the open slab. -/
  corner : ∀ v, (L.corner v).2.2 ∈ Ioo (0 : ℝ) 1
  /-- The strands are attached to the sides, from left to right. -/
  place : ∀ s i, L.place ⟨s, i⟩ ∈ L.side s ∧
    ∀ j, i < j → (L.place ⟨s, i⟩).2.1 < (L.place ⟨s, j⟩).2.1
  /-- A strand leaves the side where it starts vertically. -/
  tail : ∀ s p, Γ.tail s = .inr p → ∃ h > 0, (L.stop s).1 =
    L.place p + (0, 0, outward p.1.1.above * h)
  /-- A strand reaches the side where it ends vertically. -/
  head : ∀ s p, Γ.head s = .inr p → ∃ h > 0, (L.start s).1 =
    L.place p + (0, 0, outward p.1.1.above * h)
  /-- The framing is not tangent to the segments. -/
  framing : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(L.stop s).1 - (L.start s).1, AffineMap.lineMap (L.start s).2 (L.stop s).2 t]
  /-- The framing is not tangent where the strand turns at a corner. -/
  turn : ∀ s s' v, Γ.head s = .inl v → Γ.tail s' = .inl v → ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![AffineMap.lineMap ((L.stop s).1 - (L.start s).1)
      ((L.stop s').1 - (L.start s').1) t, L.normal v]
  /-- Two segments have only corners in common. -/
  inter : ∀ s s', s ≠ s' → segment ℝ (L.start s).1 (L.stop s).1 ∩
    segment ℝ (L.start s').1 (L.stop s').1 ⊆ {q | ∃ v, q = L.corner v ∧
      (Γ.head s = .inl v ∧ Γ.tail s' = .inl v ∨ Γ.tail s = .inl v ∧ Γ.head s' = .inl v)}
  /-- The coupons are disjoint. -/
  disjoint : Pairwise fun c c' => Disjoint (Icc (L.lower c) (L.upper c))
    (Icc (L.lower c') (L.upper c'))
  /-- A segment meets a coupon only where it is attached. -/
  inter_coupon : ∀ s c, segment ℝ (L.start s).1 (L.stop s).1 ∩ Icc (L.lower c) (L.upper c) ⊆
    {q | ∃ top i, q = L.place ⟨.base c top, i⟩}

end Layout

end PolygonalRibbonGraph

end Published2
