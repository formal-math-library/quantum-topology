/-
The conjugacy class of deck transformations that belongs to a closed curve.
-/
import Canon.Surface.CurveGraph
import Mathlib.Algebra.Group.Conj

/-!
# Closed curves and conjugacy classes of deck transformations

Let `p : X → S` be the universal covering of a surface, and let `G` be its group of deck
transformations.  A closed curve of `S`, run through once, lifts to a path in `X` from a point `x`
to a point `g x`, for one element `g` of `G`.  Another lift gives a conjugate of `g`, and so does
another curve that is homotopic to the first.  So a conjugacy class of `G` belongs to each class of
closed curves, up to their direction.

If the surface is hyperbolic, then `X` is the upper half-plane and `G` is a Fuchsian group.  Its
element `g` is hyperbolic, and the lifts of a closed geodesic run along the axis of `g`.

## Main definition

* `Published2.CurveConjugacy.Corresponds p κ a`: the conjugacy class `κ` of `G` belongs to the class
  `a` of essential simple closed curves.
-/

open Set Surface

namespace Published2.CurveConjugacy

/-- Let the group `G` act on the universal covering `p : X → S` of a surface by deck
transformations.  The conjugacy class `κ` of `G` *corresponds* to the free isotopy class `a` of
essential simple closed curves if a curve of the class `a` can be run through once by a path that
has a lift from a point `x` to `g x`, for an element `g` of `κ`.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Section 4.1.5,
after Exercise 4.1.12; Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II,
Corollary 1.60)
Convention: the curves have no direction, so the conjugacy class of `g⁻¹` corresponds to `a`, too; `p` may be any map and `G` any group that acts on `X`, but they are meant to be the universal covering and its group of deck transformations. -/
def Corresponds {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S] [Group G] [MulAction G X]
    (p : X → S) (κ : ConjClasses G) (a : EssentialCurveClass S) : Prop :=
  ∃ g ∈ κ.carrier, ∃ (x : X) (γ : Path x (g • x)), InjOn (p ∘ γ) {1}ᶜ ∧ range (p ∘ γ) ∈ a

end Published2.CurveConjugacy
