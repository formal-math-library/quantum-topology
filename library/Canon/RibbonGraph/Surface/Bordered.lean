/-
Ribbon diagrams of a surface that may have a boundary, with their isotopies and their category,
after Cooke, Excision of skein categories and factorisation homology, Definitions 1.3 to 1.5.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data
import Canon.RibbonGraph.Skein

/-!
# Ribbon diagrams of a surface with boundary

A surface `Σ` that may have a boundary is given as a set `S` in an oriented surface `M` without
boundary. Such an `M` exists for every smooth oriented surface, by adding an open collar along
the boundary, and `Σ` is then a closed subset of it; the tangent planes of `Σ`, also at its
boundary, are those of `M`, and a smooth map into `Σ` is a smooth map into `M` with values in `S`.
The definitions make sense for every subset of `M`.

A ribbon diagram of `Σ` is a ribbon diagram over `M` with all its points in `S × [0, 1]`, so a
point of an object, a ribbon or a coupon may lie over the boundary of `Σ`.

An isotopy moves a ribbon diagram through ribbon diagrams and is fixed except in the interior of
one 3-ball of `Σ × [0, 1]`. It is given by a motion of space or by a smooth family of diagrams. In
such a family a ribbon may bend near the coupon that it is attached to, which no smooth motion of
space does to a ribbon that continues its coupon smoothly. For a surface without boundary the
isotopy classes of diagrams form the category `Published3.RibbonIsotopyCat`. The isotopies of
`RibbonGraphB.SurfaceDiagram.Isomorphic` are motions of space only, so fewer diagrams are
isomorphic there.

## Main definitions

* `RibbonGraphB.BoundaryIn`, `RibbonGraphB.DiagramIn`: the objects and the diagrams of `Σ`.
* `RibbonGraphB.DiagramIn.IsIsotopy`, `RibbonGraphB.DiagramIn.IsDeformation`: the isotopies that
  are fixed except in the interior of one 3-ball, by motions of space and by families of diagrams.
* `RibbonGraphB.DiagramIn.Isomorphic`: diagrams joined by finitely many such isotopies.
* `RibbonGraphB.RibbonCatIn`: the linear category of ribbon diagrams of `Σ`.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

open FurtherNotions FurtherNotions.CouponTurn
open FurtherNotions.RibbonGraphB.SurfaceDiagram (IsSmoothFamily dataAt)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- A finite set of framed, coloured, directed points of `M`, all of whose positions lie in the
set `S`: an object over the surface `S`. A framing at a boundary point of the surface is a
non-zero vector of the tangent plane there. -/
abbrev BoundaryIn (S : Set M) (C : Type u) :=
  {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens M) C // ∀ a ∈ X.pts, a.1.proj ∈ S}

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Set M}

/-- A coloured ribbon diagram over `M` all of whose points lie over the set `S`: a diagram of
the surface `S`. -/
abbrev DiagramIn (X Y : BoundaryIn S C) :=
  {T : SurfaceDiagram (⊤ : Opens M) X.1 Y.1 // T.support ⊆ S ×ˢ (univ : Set ℝ)}

namespace DiagramIn

/-- The set `W` of points of `M × ℝ` is, over the surface `S`, in the interior of a 3-ball.

It is open and at heights in `(0, 1)`, and there is a closed 3-ball over the closure of `S`, at
heights in `[0, 1]`, inside which `W` meets the closure of `S` times the line. So the interior is
that relative to `S × [0, 1]`, and a ball may meet the boundary of the surface. -/
def IsInBall (S : Set M) (W : Set (M × ℝ)) : Prop :=
  IsOpen W ∧ W ⊆ (univ : Set M) ×ˢ Ioo (0 : ℝ) 1 ∧
    ∃ B : Set (M × ℝ), Nonempty (B ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      B ⊆ closure S ×ˢ Icc (0 : ℝ) 1 ∧ W ∩ closure S ×ˢ (univ : Set ℝ) ⊆ B

variable {X Y : BoundaryIn S C}

/-- The deformation `H` of `M × ℝ` is an isotopy from the diagram `T` to the diagram `T'` of the
surface `S` that is fixed except in the interior of a 3-ball.

It is smooth in the time and the point together, it starts at the identity, and it moves no point
outside a set that is in the interior of a 3-ball over the surface. At each time in `[0, 1]` it
carries `T` injectively onto a diagram of the same surface, with the same bottom and top, and at
the time `1` onto `T'`, whatever the parameters of the coupons are. -/
def IsIsotopy (H : ℝ → M × ℝ → M × ℝ) (T T' : DiagramIn X Y) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => H z.1 z.2) ∧
    (∀ q, H 0 q = q) ∧
    (∃ W, IsInBall S W ∧ ∀ t, ∀ q ∉ W, H t q = q) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, InjOn (H t) T.1.support ∧
      ∃ E : DiagramIn X Y, E.1.figure = T.1.figure.mapSpace (H t)) ∧
    forgetParameters T'.1.figure = forgetParameters (T.1.figure.mapSpace (H 1))

/-- A smooth family of diagrams of the surface `S` leads from the diagram `T` to the diagram `T'`
and is fixed except in the interior of a 3-ball.

The curves and the framings of the ribbons and the squares of the coupons of `T` depend smoothly on
a time in `[0, 1]`. At every time they form, with the coloured ribbon graph of `T`, a diagram of the
same surface with the same bottom and top; at the time `0` this is `T` and at the time `1` it is
`T'`. There is a set in the interior of a 3-ball over the surface such that every point of the
diagram stays in this set or, with its framing, stays where it is. -/
def IsDeformation (T T' : DiagramIn X Y) : Prop :=
  ∃ (γ : Fin T.1.graph.ribbons → ℝ × ℝ → M × ℝ) (ν : Fin T.1.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ)
    (κ : Fin T.1.graph.coupons → ℝ × ℝ × ℝ → M × ℝ),
    IsSmoothFamily (Icc 0 1) γ ν κ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ E : DiagramIn X Y, E.1.data = dataAt T.1.colouring γ ν κ t) ∧
      T.1.data = dataAt T.1.colouring γ ν κ 0 ∧ T'.1.data = dataAt T.1.colouring γ ν κ 1 ∧
      ∃ W, IsInBall S W ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r (0, s) ∈ W ∧ γ r (t, s) ∈ W ∨
          γ r (t, s) = γ r (0, s) ∧ ν r (t, s) = ν r (0, s)) ∧
        ∀ c, ∀ q ∈ unitSquare, κ c (0, q) ∈ W ∧ κ c (t, q) ∈ W ∨ κ c (t, q) = κ c (0, q)

/-- Two coloured ribbon diagrams of a surface, which may have a boundary, are isomorphic, or
isotopic, if finitely many isotopies in succession, each run either way, lead from one to the
other. Each isotopy is fixed except in the interior of some 3-ball of the surface times `[0, 1]`.
It moves the diagram through diagrams of the surface with the same bottom and top, and it keeps the
attachments of ribbons to coupons, the directions and the colours.

An isotopy is given by a motion of space or by a smooth family of diagrams. The parameters of
ribbons and coupons do not count. In a smooth family a ribbon may slide along the base of the coupon
that it is attached to, past no other ribbon, and a coupon may bend away from its ribbons: how
closely a ribbon touches its coupon does not matter. For the whole of a Hausdorff surface without
boundary the balls do not matter either: two diagrams are isomorphic exactly when motions of space
and smooth families of diagrams join them. This relation defines the category
`Published3.RibbonIsotopyCat`.

See more: standard textbooks
See more: cooke-excision-skein-categories p.5
Convention: the surface, with or without boundary, is a subset `S` of an oriented `M` without boundary (add an open collar); the interior of a ball is that in `S × [0, 1]`; isotopies, run either way, are smooth maps of `M × ℝ` injective on the diagram, or smooth families of diagrams on one ribbon graph. -/
def Isomorphic (T T' : DiagramIn X Y) : Prop :=
  Relation.EqvGen (fun T₁ T₂ => (∃ H, IsIsotopy H T₁ T₂) ∨ IsDeformation T₁ T₂) T T'

end DiagramIn

/-- The objects over the surface `S`, as the vertices of the quiver whose arrows are the
coloured ribbon diagrams of the surface. -/
def InQuiver (S : Set M) (C : Type u) : Type _ :=
  BoundaryIn S C

instance InQuiver.quiver (S : Set M) : Quiver (InQuiver S C) :=
  ⟨fun X Y => DiagramIn (X : BoundaryIn S C) Y⟩

/-- The relations between composable sequences of diagrams of the surface `S`: isomorphic
diagrams are related, two diagrams in succession are related to each of their stacks, and
vertical ribbons are related to the empty sequence. -/
def ribbonRelIn (S : Set M) (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : HomRel (Paths (InQuiver S C)) :=
  stackRel (V := InQuiver S C) (fun T T' => DiagramIn.Isomorphic T T')
    (fun F G H => SurfaceDiagram.IsStack F.1 G.1 H.1) fun E => SurfaceDiagram.IsVertical E.1

/-- The category of `C`-coloured ribbon diagrams of an oriented surface that may have a
boundary, with coefficients in `k`.

The surface is the set `S` in `M`. An object is a finite set of framed points of `S` at distinct
positions, on the boundary or not, each with a colour and a direction. The category is
`k`-linear, and it is generated by the diagrams of `S`, each a morphism from its bottom to its
top, taken up to isomorphism; the composite of two diagrams is their stack, the first in the
lower half of `S × [0, 1]` and the second in the upper half, and vertical ribbons over an object
are its identity. For the whole of a Hausdorff surface without boundary the morphisms are the linear
combinations of the morphisms of `Published3.RibbonIsotopyCat`, the isotopy classes of diagrams. The
category `RibbonGraphB.SurfaceRibbonCat` has more morphisms, because its isotopies are motions of
space only.

See more: standard textbooks
See more: cooke-excision-skein-categories p.5
Convention: the surface, with or without boundary, is a subset `S` of an oriented surface `M` without boundary (add an open collar); it is presented by the diagrams and the source's identifications; colours need only a monoidal category with right duals; `f ≫ g` is g ∘ f. -/
abbrev RibbonCatIn (k : Type w) [CommRing k] (S : Set M) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] :=
  Free k (Quotient (ribbonRelIn S C))

/-- An object over the surface `S` as an object of the category of its ribbon diagrams. -/
def RibbonCatIn.of (k : Type w) [CommRing k] (X : BoundaryIn S C) : RibbonCatIn k S C :=
  Free.of k ((Quotient.functor (ribbonRelIn S C)).obj ((Paths.of (InQuiver S C)).obj X))

/-- The morphism given by one diagram of the surface: its class, with coefficient `1`. -/
def DiagramIn.toHom (k : Type w) [CommRing k] {X Y : BoundaryIn S C} (T : DiagramIn X Y) :
    RibbonCatIn.of k X ⟶ RibbonCatIn.of k Y :=
  (Free.embedding k (Quotient (ribbonRelIn S C))).map
    ((Quotient.functor (ribbonRelIn S C)).map ((Paths.of (InQuiver S C)).map T))

end RibbonGraphB

end
