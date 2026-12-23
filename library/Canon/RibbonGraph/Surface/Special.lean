/-
Special ribbon graphs, after Andersen and Ueno, Construction of the Reshetikhin–Turaev TQFT
from conformal field theory, Section 3.2.
-/
import Canon.Lemmas.RibbonGraph.Witness
import Canon.Published5.RibbonIsotopy

/-!
# Special ribbon graphs

A ribbon graph in a thickened disc has its boundary on two framed sets of points: the first on
the bottom disc and the second, with its signs reversed, on the top disc, a boundary point
being positive when its band is outgoing. The ribbon graph is special for an integer `N` when
every coupon of it has `N` bands, all coming in or all going out. Ribbon graphs are taken up to
isotopy fixed on the boundary, so a special ribbon graph is a class of diagrams.

The disc is an open subset `U` of an oriented surface, and the ribbon graphs over it are the
diagrams `RibbonGraphB.SurfaceDiagram` up to `Published5.RibbonIsotopic`: an isotopy moves a
ribbon graph through ribbon graphs, so coupons may be bent and bands may slide along them. A band
is outgoing at a boundary point when it is directed out of `U × [0, 1]` there. So the positive
points of the two framed sets are those whose bands are directed downwards, while a point of a
diagram is positive when its band is directed upwards: the diagrams of the ribbon graphs
between two framed sets of points run between these sets with their signs reversed.

## Main definitions

* `RibbonGraphB.IsSpecialCoupon`: a coupon of a ribbon graph has `N` bases of ribbons attached
  along one of its bases and none along the other, all directed into it or all out of it.
* `RibbonGraphB.SurfaceDiagram.IsSpecial`: every coupon of a diagram is special.
* `RibbonGraphB.SurfaceDiagram.IsotopyClass`, `RibbonGraphB.SurfaceDiagram.isotopyClass`: the
  ribbon graphs between two boundaries up to isotopy, and the class of a diagram.
* `RibbonGraphB.SurfaceBoundary.neg`: a framed set of points with its signs reversed.
* `RibbonGraphB.SpecialRibbonGraph`: the special ribbon graphs between two framed sets of
  points, with the one colour and the one coupon label of `RibbonGraphB.Dot`.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

namespace RibbonGraphB

/-- The coupon `c` of the ribbon graph `Γ` is special for the number `N`: one of its two bases
carries exactly `N` bases of ribbons and the other base carries none, and at these bases
the ribbons are all directed into the coupon or all directed out of it. A ribbon is directed
into the coupon at an attached base when that base is its last point: its top base if its
direction is `+`, its bottom base if its direction is `-`. -/
def IsSpecialCoupon (Γ : RibbonGraphB) (N : ℕ) (c : Fin Γ.coupons) : Prop :=
  (∃ side, (Γ.legs c side).length = N ∧ Γ.legs c (!side) = []) ∧
    ((∀ top, ∀ b ∈ Γ.legs c top, Γ.dir b.1 = b.2) ∨
      ∀ top, ∀ b ∈ Γ.legs c top, Γ.dir b.1 = !b.2)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M}

/-- The diagram `T` over a surface is special for the number `N`: every coupon of its ribbon
graph has `N` bases of ribbons attached on one side and none on the other, all directed into it
or all directed out of it. -/
def SurfaceDiagram.IsSpecial {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (N : ℕ)
    (T : SurfaceDiagram U A B) : Prop :=
  ∀ c, T.graph.IsSpecialCoupon N c

/-- The ribbon graphs over the surface `U` with bottom `A` and top `B`, up to isotopy fixed on
the boundary: the classes of the diagrams over `U` from `A` to `B` under
`Published5.RibbonIsotopic`. -/
def SurfaceDiagram.IsotopyClass (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) : Type _ :=
  Quot (Published5.RibbonIsotopic (A := A) (B := B))

/-- The class of a diagram over a surface up to isotopy fixed on the boundary. -/
def SurfaceDiagram.isotopyClass {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (T : SurfaceDiagram U A B) : SurfaceDiagram.IsotopyClass A B :=
  Quot.mk _ T

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- The framed set of points `-A`: the points of the framed set of points `A`, with their
framings and their colours, each with its sign reversed. -/
def SurfaceBoundary.neg (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C where
  pts := (fun a => (a.1, a.2.1, !a.2.2)) '' A.pts
  finite := A.finite.image _
  mem_surface := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_surface a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [A.position_injective a ha b hb h]

/-- The special ribbon graphs for the number `N`, over the surface `U`, between the framed sets
of points `A` and `B`: the ribbon graphs in `U × [0, 1]` with boundary `A × {0} ⊔ -B × {1}`, up
to isotopy fixed on the boundary, all of whose coupons have `N` bands attached to one base and
none to the opposite one, all incoming or all outgoing.

These ribbon graphs carry no colours: the colours are taken in the category `RibbonGraphB.Dot`
with one object and one morphism, so every band has the one colour and every coupon the one
label, which is the label `1^N` of a special coupon.

A boundary point is positive when its band is outgoing, directed out of `U × [0, 1]`: downwards
on the bottom, where the boundary is `A`, and upwards on the top, where the boundary is `B`
with its signs reversed. So a point of `A` or of `B` is positive exactly when its band is
directed downwards. A point of a diagram is positive when its band is directed upwards, so the
diagrams of these ribbon graphs are the diagrams over `U` from `A.neg` to `B.neg`, and a ribbon
graph is the class of such a diagram under `RibbonGraphB.SurfaceDiagram.Isomorphic`. It is
special when it is the class of a diagram every coupon of which has exactly `N` bases of
ribbons attached, all along the same base of the coupon, with all these ribbons directed into
the coupon or all directed out of it;
then every diagram of the class is such.

See more: andersen-ueno-rt-from-cft p.9
See more: andersen-ueno-rt-from-cft p.10
See more: andersen-ueno-rt-from-cft p.9
Convention: outgoing means leaving `U × Icc 0 1` (Turaev: positive points of `A`, `B` have bands pointing down), diagrams (positive up) run `A.neg` to `B.neg`; the disc is any open set of an oriented surface; the N bands share either one base of the coupon; `Dot` has only colour and label 1^N; `N` may be 0, 1. -/
def SpecialRibbonGraph (N : ℕ) (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U Dot.{0}) : Type _ :=
  {R : SurfaceDiagram.IsotopyClass.{0, 0} A.neg B.neg //
    ∃ T : SurfaceDiagram U A.neg B.neg, T.IsSpecial N ∧ T.isotopyClass = R}

end RibbonGraphB
