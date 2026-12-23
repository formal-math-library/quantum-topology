/-
The monoidal structure, the duals, the braiding and the twist of the category of coloured ribbon
diagrams over the square, after Cooke, Excision of skein categories and factorisation homology,
Remark 1.7.
-/
import Canon.RibbonGraph.Hom
import Canon.Lemmas.RibbonGraph.Block
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The ribbon structure of the category of coloured ribbon diagrams over the square

The square is the product of the interval `[0, 1]` of the first coordinate `x` with the interval
`[0, 1]` of the second coordinate `y`. Two copies of the square are retracted in the second
coordinate, one onto the half `y < 1 / 2` and one onto the half `y > 1 / 2`, and this
juxtaposition is the tensor product of objects and of diagrams. All structure morphisms are
given by moving blocks: an object is carried, at each height of the cube, by an affine map of
the square which varies with the height.

## Main definitions

* `RibbonGraphB.Boundary.tensor`, `RibbonGraphB.Boundary.empty`, `RibbonGraphB.Boundary.dual`:
  the tensor product of two objects, the unit object and the dual of an object.
* `RibbonGraphB.Diagram.IsTensor`: a diagram is the juxtaposition of two diagrams.
* `RibbonGraphB.Boundary.tubeFigure`: the figure swept by an object carried along a path of
  blocks.
* `RibbonGraphB.Boundary.arcsFigure`: the figure of the arcs that join the points of an object
  to the points of its dual, pushed apart by a number that is admissible in the sense of
  `RibbonGraphB.Boundary.IsPush`.
* `RibbonGraphB.RibbonCat.IsCrossingTwist.IsJuxtaposition`: a monoidal structure is the one of
  juxtaposition.
* `RibbonGraphB.RibbonCat.IsCrossingTwist`: a monoidal structure, duals, a braiding and a twist
  are the ones given by juxtaposition, by reversing directions, by crossing ribbons and by
  twisting ribbons.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Block

/-- The retraction of the square onto its half `y < 1 / 2`: `(x, y) ↦ (x, y / 2)`. -/
def lHalf : Block :=
  rect 0 1 0 (1 / 2)

/-- The retraction of the square onto its half `y > 1 / 2`: `(x, y) ↦ (x, (1 + y) / 2)`. -/
def rHalf : Block :=
  rect 0 1 (1 / 2) (1 / 2)

/-- The retraction of the square onto its front half `x > 1 / 2`, the half nearer to the viewer:
`(x, y) ↦ ((1 + x) / 2, y)`. -/
def front : Block :=
  rect (1 / 2) (1 / 2) 0 1

/-- The retraction of the square onto its back half `x < 1 / 2`: `(x, y) ↦ (x / 2, y)`. -/
def back : Block :=
  rect 0 (1 / 2) 0 1

/-- The straight path of blocks from `m` to `m'`: it rests at `m` up to the height `1 / 3`, moves
along the segment from `m` to `m'`, and rests at `m'` from the height `2 / 3` on. -/
def slide (m m' : Block) (t : ℝ) : Block :=
  (1 - smoothStep (1 / 3) (2 / 3) t) • m + smoothStep (1 / 3) (2 / 3) t • m'

/-- The path of blocks that runs along three segments in succession, from `m₀` to `m₁` between
the heights `1 / 9` and `2 / 9`, from `m₁` to `m₂` between the heights `4 / 9` and `5 / 9`, and
from `m₂` to `m₃` between the heights `7 / 9` and `8 / 9`, and rests in between. -/
def slide3 (m₀ m₁ m₂ m₃ : Block) (t : ℝ) : Block :=
  m₀ + smoothStep (1 / 9) (2 / 9) t • (m₁ - m₀) + smoothStep (4 / 9) (5 / 9) t • (m₂ - m₁) +
    smoothStep (7 / 9) (8 / 9) t • (m₃ - m₂)

/-- The square scaled by the factor `c` and then rotated by the angle `φ`, both about its
centre; the rotation turns the direction of the first coordinate towards the direction of the
second. -/
def spin (c φ : ℝ) : Block :=
  ((1 / 2 - c * (Real.cos φ - Real.sin φ) / 2, 1 / 2 - c * (Real.sin φ + Real.cos φ) / 2),
    (c * Real.cos φ, c * Real.sin φ), (-(c * Real.sin φ), c * Real.cos φ))

/-- The path of blocks of a full turn: the square shrinks to half its size between the heights
`1 / 9` and `2 / 9`, makes one full turn about its centre between the heights `4 / 9` and
`5 / 9`, from the first coordinate direction towards the second, and grows back between the
heights `7 / 9` and `8 / 9`. -/
def fullTurn (t : ℝ) : Block :=
  spin (1 - (smoothStep (1 / 9) (2 / 9) t - smoothStep (7 / 9) (8 / 9) t) / 2)
    (2 * Real.pi * smoothStep (4 / 9) (5 / 9) t)

/-- The path of blocks of a crossing, from the block `m` to the block `m'` through the half `h`
of the square: the block is compressed by `h` between the heights `1 / 9` and `2 / 9`, moves in
this half from the place of `m` to the place of `m'` between the heights `4 / 9` and `5 / 9`,
and is expanded again between the heights `7 / 9` and `8 / 9`. -/
def cross (h m m' : Block) (t : ℝ) : Block :=
  slide3 m (h.comp m) (h.comp m') m' t

end Block

namespace Boundary

/-- The object with no point, which is the unit object. -/
def empty : Boundary C where
  pts := ∅
  finite := Set.finite_empty
  mem_openSquare := by simp
  framing_ne_zero := by simp
  position_injective := by simp

/-- A framed, coloured, directed point of the square moved by a block: the position is moved by
the block, the framing vector by its linear part, and the colour and direction are kept. -/
def movePt (m : Block) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  (m.app a.1, m.lin a.2.1, a.2.2)

/-- The tensor product of two objects: the points of the first object, moved into the half
`y < 1 / 2` of the square by `(x, y) ↦ (x, y / 2)`, together with the points of the second
object, moved into the half `y > 1 / 2` by `(x, y) ↦ (x, (1 + y) / 2)`. Framing vectors are moved
by the derivative of these maps. -/
def tensor (A B : Boundary C) : Boundary C where
  pts := movePt Block.lHalf '' A.pts ∪ movePt Block.rHalf '' B.pts
  finite := (A.finite.image _).union (B.finite.image _)
  mem_openSquare := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · have h := A.mem_openSquare a ha
      simp only [openSquare, mem_prod, mem_Ioo] at h
      simp only [movePt, Block.lHalf, Block.app_rect, openSquare, mem_prod, mem_Ioo]
      refine ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2]⟩
    · have h := B.mem_openSquare a ha
      simp only [openSquare, mem_prod, mem_Ioo] at h
      simp only [movePt, Block.rHalf, Block.app_rect, openSquare, mem_prod, mem_Ioo]
      refine ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, by linarith [h.2.1], by linarith [h.2.2]⟩
  framing_ne_zero := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · intro h0
      apply A.framing_ne_zero a ha
      simp only [movePt, Block.lHalf, Block.lin_rect, Prod.mk_eq_zero] at h0
      exact Prod.ext (by simpa using h0.1) (by simpa using h0.2)
    · intro h0
      apply B.framing_ne_zero a ha
      simp only [movePt, Block.rHalf, Block.lin_rect, Prod.mk_eq_zero] at h0
      exact Prod.ext (by simpa using h0.1) (by simpa using h0.2)
  position_injective := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) h
    · have e : a = b := by
        apply A.position_injective a ha b hb
        simp only [movePt, Block.lHalf, Block.app_rect, Prod.mk.injEq] at h
        exact Prod.ext (by linarith [h.1]) (by linarith [h.2])
      rw [e]
    · exfalso
      have h1 := A.mem_openSquare a ha
      have h2 := B.mem_openSquare b hb
      simp only [openSquare, mem_prod, mem_Ioo] at h1 h2
      simp only [movePt, Block.lHalf, Block.rHalf, Block.app_rect, Prod.mk.injEq] at h
      linarith [h.2, h1.2.1, h1.2.2, h2.2.1, h2.2.2]
    · exfalso
      have h1 := B.mem_openSquare a ha
      have h2 := A.mem_openSquare b hb
      simp only [openSquare, mem_prod, mem_Ioo] at h1 h2
      simp only [movePt, Block.lHalf, Block.rHalf, Block.app_rect, Prod.mk.injEq] at h
      linarith [h.2, h1.2.1, h1.2.2, h2.2.1, h2.2.2]
    · have e : a = b := by
        apply B.position_injective a ha b hb
        simp only [movePt, Block.rHalf, Block.app_rect, Prod.mk.injEq] at h
        exact Prod.ext (by linarith [h.1]) (by linarith [h.2])
      rw [e]

/-- The dual of an object: the same points with the same framings and colours, and with the
opposite directions. -/
def dual (A : Boundary C) : Boundary C where
  pts := (fun a => (a.1, a.2.1, a.2.2.1, !a.2.2.2)) '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [A.position_injective a ha b hb h]

/-- The figure swept by an object carried along a path of blocks: the figure of vertical
ribbons over the points of the object, moved at each height `t` by the block `P t`. -/
def tubeFigure (A : Boundary C) (P : ℝ → Block) : Figure C :=
  A.cylinder.map (Block.tube P)

/-- The figure of the associator of three objects: the vertical ribbons over `A`, `B` and `D`,
each carried along the straight path of blocks from its place in `(A ⊗ B) ⊗ D` to its place in
`A ⊗ (B ⊗ D)`. -/
def assocFigure (A B D : Boundary C) : Figure C :=
  A.tubeFigure (Block.slide (Block.lHalf.comp Block.lHalf) Block.lHalf) ⊔
    B.tubeFigure (Block.slide (Block.lHalf.comp Block.rHalf) (Block.rHalf.comp Block.lHalf)) ⊔
    D.tubeFigure (Block.slide Block.rHalf (Block.rHalf.comp Block.rHalf))

/-- The figure of the braiding of two objects: the vertical ribbons over `A` cross from the
half `y < 1 / 2` to the half `y > 1 / 2` through the front half of the square, and the vertical
ribbons over `B` cross the other way through the back half. -/
def braidFigure (A B : Boundary C) : Figure C :=
  A.tubeFigure (Block.cross Block.front Block.lHalf Block.rHalf) ⊔
    B.tubeFigure (Block.cross Block.back Block.rHalf Block.lHalf)

end Boundary

/-- The profile of the middle part of an arc: a smooth function of the parameter of the arc
that is `0` up to `1 / 6` and from `5 / 6` on, and `1` between `1 / 3` and `2 / 3`. -/
def arcBump (s : ℝ) : ℝ :=
  smoothStep (1 / 6) (1 / 3) s - smoothStep (2 / 3) (5 / 6) s

/-- The profile of the distance of an arc from the face of its ends: a smooth function of the
parameter of the arc that is `s` up to `1 / 3` and `1 - s` from `2 / 3` on, and that increases
to its largest value `1 / 2`, taken at `1 / 2`, and then decreases. -/
def arcHeight (s : ℝ) : ℝ :=
  s - (2 * s - 1) * smoothStep (1 / 3) (2 / 3) s

/-- The arc that joins the point over `(x, y / 2)` to the point over `(x, (1 + y) / 2)`, where
`p = (x, y)`, with both ends on the top face of the cube (`top = true`) or both ends on the
bottom face (`top = false`), pushed by `c` in the first coordinate direction: it is vertical
near its ends, reaches the height `1 / 2` in the middle, and crosses from the half `y < 1 / 2`
to the half `y > 1 / 2` in the plane of first coordinate `x + c * y`. For `c = 0` it stays in
the plane of constant first coordinate through its ends. -/
def arc (top : Bool) (c : ℝ) (p : ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + c * p.2 * arcBump s, p.2 / 2 + smoothStep (1 / 3) (2 / 3) s / 2,
    level top - outward top * arcHeight s)

/-- The framing vector, at the parameter `s`, of the arc of a point framed by `v`: a horizontal
vector which near the ends of the arc is `v` moved into a half of the square, `(v.1, v.2 / 2)`,
and in the middle is the first coordinate direction when `0 ≤ v.1` and its opposite when
`v.1 < 0`; in between it runs along the segment that joins the two. -/
def arcFraming (v : ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - arcBump s) * v.1 + arcBump s * (if 0 ≤ v.1 then 1 else -1),
    (1 - arcBump s) * (v.2 / 2), 0)

/-- The figure of the single ribbon of colour `X` along the arc `arc top c p`, for parameters in
`[0, 1]`, framed by `arcFraming v`, and directed along the arc when `σ = 1` and against it when
`σ = -1`. -/
def arcFigure (top : Bool) (c : ℝ) (p v : ℝ × ℝ) (σ : ℝ) (X : C) : Figure C :=
  ({z | ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > 0, ∃ b > (0 : ℝ), ∃ e : ℝ,
    z = (arc top c p s, (a * σ) • deriv (arc top c p) s,
      b • arcFraming v s + e • deriv (arc top c p) s, X)}, ∅)

namespace Boundary

/-- The figure of the arcs over an object, pushed by `c`: for each point of the object, at the
position `p`, framed by `v`, of colour `X` and of direction `d`, the ribbon of colour `X` along
the arc `arc top c p`, framed by `arcFraming v`, and directed against the arc when `d` is `+`
and along it when `d` is `-`. -/
def arcsFigure (top : Bool) (c : ℝ) (A : Boundary C) : Figure C :=
  ⨆ a ∈ A.pts, arcFigure top c a.1 a.2.1 (-outward a.2.2.2) a.2.2.1

/-- The number `c` is an admissible push for the arcs over the object `A`: it is not negative,
the pushed arcs stay inside the cube, and the numbers `x + c * y` of the points `(x, y)` of `A`
increase in the order in which a point comes before another when its first coordinate is
smaller, or when the first coordinates are equal and its second coordinate is smaller. Then
the arcs over distinct points do not meet, and where two of them cross, seen along the first
coordinate, the arc of the later point is in front. -/
def IsPush (A : Boundary C) (c : ℝ) : Prop :=
  0 ≤ c ∧ (∀ a ∈ A.pts, a.1.1 + c * a.1.2 < 1) ∧
    ∀ a ∈ A.pts, ∀ b ∈ A.pts, a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 ∧ a.1.2 < b.1.2 →
      a.1.1 + c * a.1.2 < b.1.1 + c * b.1.2

end Boundary

/-- The diagram `H` is the juxtaposition of the diagrams `F` and `G`: its figure is the union of
the figure of `F` retracted into the half `y < 1 / 2` of the cube and of the figure of `G`
retracted into the half `y > 1 / 2`. -/
def Diagram.IsTensor {A B A' B' : Boundary C} (F : Diagram A B) (G : Diagram A' B')
    (H : Diagram (A.tensor A') (B.tensor B')) : Prop :=
  H.figure = F.figure.map (Block.tube fun _ => Block.lHalf) ⊔
    G.figure.map (Block.tube fun _ => Block.rHalf)

variable {k : Type w} [CommRing k]

/-- The monoidal structure `M` on the category of coloured ribbon diagrams is the one induced by
the juxtaposition of two copies of the square, each retracted in its second coordinate.

* The tensor product of two objects is `RibbonGraphB.Boundary.tensor`, and the unit object is the
  empty set of points.
* The tensor product of morphisms is bilinear. Any two diagrams have a juxtaposition, and the
  tensor product of the morphisms given by two diagrams is the morphism given by it.
* The associator and the two unitors are given by the diagrams of vertical ribbons carried along
  straight paths of blocks: every tensor factor slides, in the second coordinate, from its place
  in the source to its place in the target.

The source leaves the associator and the unitors implicit. Two morphisms between objects that
are equal, but not by definition, are compared as arrows. -/
def RibbonCat.IsCrossingTwist.IsJuxtaposition (M : MonoidalCategory (RibbonCat k C)) : Prop :=
  letI := M
  (∀ A B : RibbonCat k C, A ⊗ B = Boundary.tensor A B) ∧
  (𝟙_ (RibbonCat k C) = Boundary.empty) ∧
  (∀ {A B A' B' : RibbonCat k C} (f f' : A ⟶ B) (g : A' ⟶ B'),
    (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g) ∧
  (∀ {A B A' B' : RibbonCat k C} (f : A ⟶ B) (g g' : A' ⟶ B'),
    f ⊗ₘ (g + g') = f ⊗ₘ g + f ⊗ₘ g') ∧
  (∀ {A B A' B' : RibbonCat k C} (r : k) (f : A ⟶ B) (g : A' ⟶ B'),
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g)) ∧
  (∀ {A B A' B' : RibbonCat k C} (r : k) (f : A ⟶ B) (g : A' ⟶ B'),
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g)) ∧
  (∀ {A B A' B' : Boundary C} (F : Diagram A B) (G : Diagram A' B'),
    ∃ H : Diagram (A.tensor A') (B.tensor B'), F.IsTensor G H ∧
      Arrow.mk (F.hom k ⊗ₘ G.hom k) = Arrow.mk (H.hom k)) ∧
  (∀ A B D : RibbonCat k C,
    ∃ E : Diagram (Boundary.tensor (Boundary.tensor A B) D)
        (Boundary.tensor A (Boundary.tensor B D)),
      E.figure = Boundary.assocFigure A B D ∧ Arrow.mk (α_ A B D).hom = Arrow.mk (E.hom k)) ∧
  (∀ A : RibbonCat k C, ∃ E : Diagram (Boundary.tensor Boundary.empty A) A,
    E.figure = Boundary.tubeFigure A (Block.slide Block.rHalf Block.one) ∧
      Arrow.mk (λ_ A).hom = Arrow.mk (E.hom k)) ∧
  ∀ A : RibbonCat k C, ∃ E : Diagram (Boundary.tensor A Boundary.empty) A,
    E.figure = Boundary.tubeFigure A (Block.slide Block.lHalf Block.one) ∧
      Arrow.mk (ρ_ A).hom = Arrow.mk (E.hom k)

/-- The monoidal structure `M` of the category of coloured ribbon diagrams is the one induced by
juxtaposition, and its braiding `Br`, duals `Rg` and twist `ϑ` are the ones given by crossing
ribbons, by reversing directions and by twisting ribbons.

* The tensor product is the juxtaposition of
  `RibbonGraphB.RibbonCat.IsCrossingTwist.IsJuxtaposition`: the two factors are retracted, in
  the second coordinate, into the two halves of the square, the unit object is the empty set of
  points, and the associator and the unitors slide each factor straight to its place.
* The braiding of `A` and `B` is the diagram in which the ribbons over `A` pass in front of
  those over `B`: the block of `A` is compressed into the front half of the square, that of `B`
  into the back half, they exchange places in the second coordinate and expand again.
* The twist of `A` is the diagram in which the block of `A` makes one full turn, from the
  first coordinate direction towards the second.
* The dual has the opposite directions. The unit is the cap: arcs with both ends on the top
  face, joining each point of the object to the same point of its dual; the counit is the cup,
  on the bottom face. The arcs are pushed apart by any admissible number
  (`RibbonGraphB.Boundary.IsPush`), which may be `0` when the first coordinates are distinct.

See more: cooke-excision-skein-categories p.5 ; cooke-excision-skein-categories p.6
Convention: the first factor crosses in front of the second, seen from large first coordinate; the twist is the compatible full turn; associator and unitors, implicit in the source, slide each factor straight; of crossing arcs of a cap or cup that of the later point, by first then second coordinate, is in front; arc framings turn to the first direction on their side. -/
def RibbonCat.IsCrossingTwist (M : MonoidalCategory (RibbonCat k C))
    (Br : @BraidedCategory (RibbonCat k C) _ M) (Rg : @RightRigidCategory (RibbonCat k C) _ M)
    (ϑ : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)) : Prop :=
  letI := M
  letI := Br
  letI := Rg
  RibbonCat.IsCrossingTwist.IsJuxtaposition M ∧
  (∀ A B : RibbonCat k C, ∃ E : Diagram (Boundary.tensor A B) (Boundary.tensor B A),
    E.figure = Boundary.braidFigure A B ∧ Arrow.mk (β_ A B).hom = Arrow.mk (E.hom k)) ∧
  (∀ A : RibbonCat k C, ∃ E : Diagram A A, E.figure = Boundary.tubeFigure A Block.fullTurn ∧
      Arrow.mk (ϑ.hom.app A) = Arrow.mk (E.hom k)) ∧
  (∀ A : RibbonCat k C, Aᘁ = Boundary.dual A) ∧
  (∀ (P : RibbonCat k C) (c : ℝ), Boundary.IsPush P c →
    ∃ E : Diagram Boundary.empty (Boundary.tensor P (Boundary.dual P)),
      E.figure = Boundary.arcsFigure true c P ∧ Arrow.mk (η_ P Pᘁ) = Arrow.mk (E.hom k)) ∧
  ∀ (P : RibbonCat k C) (c : ℝ), Boundary.IsPush P c →
    ∃ E : Diagram (Boundary.tensor (Boundary.dual P) P) Boundary.empty,
      E.figure = Boundary.arcsFigure false c P ∧ Arrow.mk (ε_ P Pᘁ) = Arrow.mk (E.hom k)

end RibbonGraphB

end
