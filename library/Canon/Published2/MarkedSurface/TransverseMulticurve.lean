/-
Transverse multicurves on a surface with marked points, their isotopies and their unions.
-/
import Canon.Skein.SimpleMulticurveClass

/-!
# Transverse multicurves

Let `S` be a surface with a set `M` of marked points.  The diagrams from which the skein algebras
of arcs and links are built are finite families of immersed arcs and loops: the arcs end at marked
points, nothing else meets the marked points, two strands through one point have different
directions there, and no three strands meet at a point which is not marked.  Such a family is a
transverse multicurve.  It is drawn as the union of its curves.

A transverse multicurve may be moved as long as it stays transverse, so no intersection is created
or removed on the way.  Two of them have a union when their curves together are transverse again.

Curves are those of `Skein.HomotopicMulticurves.MarkedCurve`.  Transverse multicurves with crossing
data are the links `Skein.MulticurveLink`, and the union of two links with one above the other is
`Skein.MulticurveLink.IsSuperposition`.

## Main definitions

* `Published2.TransverseMulticurve I M`: the transverse multicurves.
* `Published2.TransverseMulticurve.drawing`: the set of points of a transverse multicurve.
* `Published2.TransverseMulticurve.IsIsotopic`: isotopy through transverse multicurves.
* `Published2.TransverseMulticurve.IsUnion`: the union of two transverse multicurves.
-/

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

namespace Published2

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

variable (I M) in
/-- A **transverse multicurve** on the surface `S` with the set `M` of marked points: a finite
collection of immersed arcs and loops, the arcs ending at marked points and no other point of a
curve being marked, such that at every point the strands have different tangent directions and a
point which is not marked lies on at most two strands.

At a marked point two directions are different when the strands leave along different rays, at
another point when their tangent lines are different.  The collection has no order.

See more: muller-skein-cluster-marked-surfaces p.8
Convention: the surface is any smooth two-dimensional manifold with corners and `M` any set of points, as for `Skein.HomotopicMulticurves`; the source's surfaces are compact and oriented with finitely many marked points on the boundary. -/
structure TransverseMulticurve where
  /-- The curves, each with its multiplicity. -/
  curves : Multiset (MarkedCurve I S M)
  /-- Different strands have different directions, and crossings are double points. -/
  transverse : IsTransverseMulticurve curves

namespace TransverseMulticurve

/-- The **drawing** of a transverse multicurve: the union of its curves, a subset of the surface.

See more: muller-skein-cluster-marked-surfaces p.8 -/
def drawing (X : TransverseMulticurve I M) : Set S :=
  ⋃ c ∈ X.curves, range c.toFun

open Classical in
/-- Two transverse multicurves are **isotopic** when one is moved to the other through transverse
multicurves: a bijection `e` matches their curves, and every curve `x` of the first is deformed
into `e x`, or into `e x` run backwards, by a homotopy of curves, in such a way that at every time
the curves together form a transverse multicurve.  During the motion the ends of the arcs stay
fixed, and intersections are neither created nor removed.

See more: muller-skein-cluster-marked-surfaces p.9
Convention: this is the source's homotopy of links, for the underlying multicurves alone, without crossing data; homotopies are smooth in time and parameter together. -/
def IsIsotopic (X Y : TransverseMulticurve I M) : Prop :=
  ∃ (e : X.curves ≃ Y.curves) (F : X.curves → unitInterval → MarkedCurve I S M),
    (∀ x, MarkedCurve.IsRegularHomotopy (F x) ∧ F x 0 = x.1 ∧
      ((F x 1).toFun = (e x).1.toFun ∨ (F x 1).toFun = fun t => (e x).1.toFun (1 - t))) ∧
    ∀ s, IsTransverseMulticurve (Finset.univ.val.map fun x => F x s)

/-- The transverse multicurve `Z` is the **union** of the transverse multicurves `X` and `Y`: its
curves are those of `X` together with those of `Y`.  So `X` and `Y` have a union exactly when
their curves together are transverse.

See more: muller-skein-cluster-marked-surfaces p.11 -/
def IsUnion (X Y Z : TransverseMulticurve I M) : Prop :=
  Z.curves = X.curves + Y.curves

end TransverseMulticurve

end Published2
