/-
Relative multicurves on a surface with boundary: systems of simple closed curves and properly
embedded arcs with prescribed end points, and their isotopy classes.
-/
import Canon.Surface.Multicurve
import Canon.MarkedSurface.CurveDiagram
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Relative multicurves

On a surface `F` with boundary, a relative multicurve is a finite system of pairwise disjoint
curves of two kinds: simple closed curves in the interior of `F`, none of which bounds a disc,
and arcs that are properly embedded, that is, meet the boundary of `F` exactly in their two end
points.  The set `P` of the end points of the arcs is part of the data.  Relative multicurves
with the same end points are considered up to isotopies of `F` that fix the boundary pointwise.

## Main definitions

* `Surface.IsRelMulticurve J P C`: the subset `C` of `F` is a relative multicurve whose arcs have
  `P` as their set of end points.
* `Surface.RelMulticurveClass J P`: the type of isotopy classes of relative multicurves with end
  points `P`.  A class is used through its members: `C ∈ c` says that `C` is a relative
  multicurve in the class `c`.

For `P = ∅` there are no arcs, and a relative multicurve is a multicurve in the interior of `F`.
-/

open Topology

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The subset `C` of the surface `F` is a *relative multicurve* with end points `P`: the union
of finitely many pairwise disjoint curves, each of which is either a simple closed curve that
misses the boundary of `F` and does not bound a disc in `F`, or an arc, the image of a
topological embedding `γ` of `[0, 1]` that meets the boundary of `F` exactly in its end points
`γ 0` and `γ 1`; and `P` is the set of the end points of the arcs.  There may be no curves at
all.  Arcs are not restricted: an arc that cuts off a disc from `F` is allowed.

See more: przytycki-fundamentals-kbsm p.14
Convention: the closed curves left out are those bounding a disc, which on a surface are the null-homotopic simple closed curves; curves are topological, as in `Surface.IsMulticurve`. -/
def IsRelMulticurve (P C : Set F) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → Set F) (γ : Fin m → unitInterval → F),
    (∀ i, IsSimpleClosedCurve (c i) ∧ ¬ BoundsDisk (c i) ∧ Disjoint (c i) (J.boundary F)) ∧
    (∀ j, IsEmbedding (γ j) ∧ ∀ t, γ j t ∈ J.boundary F ↔ t = 0 ∨ t = 1) ∧
    Pairwise (Function.onFun Disjoint c) ∧
    Pairwise (Function.onFun Disjoint fun j => Set.range (γ j)) ∧
    (∀ i j, Disjoint (c i) (Set.range (γ j))) ∧
    C = (⋃ i, c i) ∪ ⋃ j, Set.range (γ j) ∧
    P = {x | ∃ j, γ j 0 = x ∨ γ j 1 = x}

/-- The type of *isotopy classes of relative multicurves* on the surface `F` with end points `P`:
the relative multicurves with end points `P`, two of them being identified when an isotopy of
`F` that fixes every boundary point carries one onto the other.  This relation is an equivalence
relation, so a class consists of the relative multicurves onto which such isotopies carry any
one of its members.

See more: przytycki-fundamentals-kbsm p.14
Convention: isotopies are continuous families of homeomorphisms of the surface starting at the identity and fixing the boundary pointwise, as in `MarkedSurface.AmbientIsotopic`. -/
def RelMulticurveClass (P : Set F) : Type _ :=
  Quot fun C C' : {C : Set F // IsRelMulticurve J P C} =>
    MarkedSurface.AmbientIsotopic (J.boundary F) C.1 C'.1

/-- A subset `C` of `F` is a member of an isotopy class `c` of relative multicurves when it is a
relative multicurve with end points `P` whose class is `c`. -/
instance (P : Set F) : Membership (Set F) (RelMulticurveClass J P) where
  mem c C := ∃ h : IsRelMulticurve J P C, Quot.mk _ ⟨C, h⟩ = c

end Surface
