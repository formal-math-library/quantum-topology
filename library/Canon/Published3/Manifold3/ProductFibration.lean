import Canon.Manifold3.SeifertFibred

/-!
# The product Seifert fibration

A surface times the circle is fibred by the circles over the points of the surface.

## Main definitions

* `Published3.IsProductFibration S`: the Seifert fibration `S` of `F × S¹` is the product
  fibration, the one by the circles `{x} × S¹`.
-/

namespace Published3

/-- The Seifert fibration `S` of the product `F × S¹` of a surface `F` with the circle is the
**product fibration**: two points of `F × S¹` lie on one fibre exactly when they lie over the same
point of `F`. The fibres are thus the circles `{x} × S¹`, one for every point `x` of `F`.

The surface may have a boundary, and it may be non-compact or disconnected. Its product with the
circle is an orientable 3-manifold, since it has a Seifert fibration.

See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, §10.2.1; Definition 10.3.7
(after Scott, 1983); Canary, McCullough, Homotopy Equivalences of 3-Manifolds and Deformation Theory
of Kleinian Groups, Example 2.1.3 -/
def IsProductFibration {F : Type*} [TopologicalSpace F]
    (S : Manifold3.SeifertFibration (F × Circle)) : Prop :=
  ∀ x y : F × Circle, S.fibres x y ↔ x.1 = y.1

end Published3
