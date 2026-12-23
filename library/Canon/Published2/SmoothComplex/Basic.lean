/-
Maps of class `C^r` from simplicial complexes to manifolds.
-/
import Canon.Topology.PiecewiseLinear.LocallyFinite
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Smooth complexes in a manifold

Whitehead and Munkres map a simplicial complex to a manifold of class `C^r`, `r ≥ 1`, by maps that
are of class `C^r` on each closed simplex.  Such a map has a differential on each simplex through a
point, and the conditions below ask these differentials to be injective: on single simplices for a
nondegenerate map, on the whole star of the point for an immersion.

## Main definitions

* `Published2.SmoothComplex.IsNondegenerateOn I r f s`: on the simplex with vertex set `s` the map
  `f` is of class `C^r` with injective differential.
* `Published2.SmoothComplex.IsNondegenerate I r K f`: the same on each simplex of the complex `K`.
* `Published2.SmoothComplex.IsImmersion I r K f`: the differentials of `f` are injective on the
  stars of the points of `K`.
* `Published2.SmoothComplex.IsEmbedding I r K f`: an immersion that is a homeomorphism onto its
  image.
* `Published2.SmoothComplex.IsOfClass I r T`: the triangulation `T` of a manifold, perhaps by an
  infinite complex, is of class `C^r`.

## Implementation notes

A map of a complex is a function on the whole ambient vector space, of which only the values on the
simplices matter.  Differentiability on a closed simplex is differentiability within this convex
set.  A derivative `L` within the simplex is determined on the directions of the simplex only, so
the conditions mention no other values of `L`.
-/

namespace Published2.SmoothComplex

open Geometry
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G]
  [NormedSpace ℝ G] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ G H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- On the closed simplex with vertex set `s`, the map `f` to the manifold `M` is *nondegenerate of
class `C^r`*, where `r ≥ 1`: it is of class `C^r` on the simplex, also along the faces, and at each
point of the simplex the differential of this restriction is injective, so that its rank is the
dimension of the simplex.  The values of `f` elsewhere do not matter.

Original citation: Munkres, Elementary Differential Topology.
See more: Saucan, A note on a theorem of Munkres, arXiv:math/0403055, Definition 2.8, footnote 4
Convention: differentiability on the closed simplex is differentiability within this convex set, so one-sided along the faces; the manifold may have boundary; for a set `s` that is not affinely independent, outside the domain, the same is asked on the convex hull of `s`. -/
def IsNondegenerateOn (r : WithTop ℕ∞) [IsManifold I r M] (f : E → M) (s : Finset E) : Prop :=
  1 ≤ r ∧ ContMDiffOn 𝓘(ℝ, E) I r f (convexHull ℝ (s : Set E)) ∧
    ∀ x ∈ convexHull ℝ (s : Set E), ∀ L,
      HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (s : Set E)) x L →
        ∀ v ∈ vectorSpan ℝ (s : Set E), L v = 0 → v = 0

/-- The map `f` from the simplicial complex `K` to the manifold `M` is *nondegenerate of class
`C^r`*: on each closed simplex of `K` it is of class `C^r`, and the differential of the restriction
has the dimension of the simplex as its rank.

Original citation: Munkres, Elementary Differential Topology.
See more: Saucan, A note on a theorem of Munkres, arXiv:math/0403055, Definition 2.8, footnote 4
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60 -/
def IsNondegenerate (r : WithTop ℕ∞) [IsManifold I r M] (K : SimplicialComplex ℝ E) (f : E → M) :
    Prop :=
  ∀ s ∈ K.faces, IsNondegenerateOn I r f s

/-- The map `f` from the simplicial complex `K` to the manifold `M` is an *immersion of class
`C^r`*, where `r ≥ 1`: it is of class `C^r` on each closed simplex of `K`, and at each point `x` of
`K` its differential is injective on the star of `x`.  This differential sends a point `y` of a
simplex through `x` to the tangent vector `L (y - x)` at `f x`, where `L` is the derivative at `x`
of the restriction of `f` to this simplex.

Original citation: Munkres, Elementary Differential Topology.
See more: Lurie, Whitehead Triangulations (18.937 lecture notes, Lecture 3), Definition 1 -/
def IsImmersion (r : WithTop ℕ∞) [IsManifold I r M] (K : SimplicialComplex ℝ E) (f : E → M) :
    Prop :=
  1 ≤ r ∧ (∀ s ∈ K.faces, ContMDiffOn 𝓘(ℝ, E) I r f (convexHull ℝ (s : Set E))) ∧
    ∀ x, ∀ s ∈ K.faces, ∀ t ∈ K.faces,
      x ∈ convexHull ℝ (s : Set E) → x ∈ convexHull ℝ (t : Set E) → ∀ L L',
        HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (s : Set E)) x L →
        HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (t : Set E)) x L' →
          ∀ y ∈ convexHull ℝ (s : Set E), ∀ z ∈ convexHull ℝ (t : Set E),
            L (y - x) = L' (z - x) → y = z

/-- The map `f` from the simplicial complex `K` to the manifold `M` is an *embedding of class
`C^r`*: an immersion of class `C^r` that is a homeomorphism from the polyhedron of `K` onto its
image.

Original citation: Munkres, Elementary Differential Topology.
See more: Lurie, Whitehead Triangulations (18.937 lecture notes, Lecture 3), Definition 1 -/
def IsEmbedding (r : WithTop ℕ∞) [IsManifold I r M] (K : SimplicialComplex ℝ E) (f : E → M) :
    Prop :=
  IsImmersion I r K f ∧ Topology.IsEmbedding fun x : K.Polyhedron => f x.1

/-- The triangulation `T` of the manifold `M` is *of class `C^r`*: on each closed simplex of its
complex, which may be infinite, the homeomorphism onto `M` is nondegenerate of class `C^r`.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.40
See more: douglas-reutter-fusion-2-categories-4-manifolds p.60 -/
def IsOfClass (r : WithTop ℕ∞) [IsManifold I r M] (T : SpaceTriangulation M E) : Prop :=
  ∀ s ∈ T.complex.faces, ∃ f : E → M,
    (∀ x : T.complex.Polyhedron, x.1 ∈ convexHull ℝ (s : Set E) → f x.1 = T.homeo x) ∧
      IsNondegenerateOn I r f s

end Published2.SmoothComplex
