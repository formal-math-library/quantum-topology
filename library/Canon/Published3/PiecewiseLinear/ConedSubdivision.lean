/-
The extension of a subdivision of a subcomplex by coning.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic

/-!
# Extending a subdivision by coning

Let a part of a simplicial complex `K` be subdivided already.  The other simplices of `K` are
subdivided one after the other, in the order of their dimensions: a simplex becomes the cone from a
point inside it, its centre, over its boundary, which is subdivided before.

* `Published3.IsConedFace K B Z c s`: the simplex `s` belongs to this subdivision of `K`.
-/

namespace Published3

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The simplices of the **subdivision of `K` by coning** that extends the subdivision `B` of the
part of `K` in the set `Z`.  They are the simplices of `B`, the empty simplex, and the cones from
the centre `c t` of a simplex `t` of `K` which does not lie in `Z`, over those simplices of the
subdivision that lie in a proper face `u` of `t`.  A simplex is given by the set of its vertices.

If the part in `Z` is a subcomplex, with `B` its own simplices, this is the derived subdivision of
`K` away from the subcomplex.  With nothing in `Z` it is a derived subdivision of `K`, the
barycentric one when the centres are the barycentres.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: standard notion (Sossinsky, Topology-2; Friedman, Singular intersection homology)
Convention: the empty simplex is counted as a simplex; a centre should be an interior point of its simplex. -/
inductive IsConedFace (K B : Geometry.SimplicialComplex ℝ E) (Z : Set E) (c : Finset E → E) :
    Finset E → Prop
  /-- The simplices of the subdivision of the part in `Z`. -/
  | base {s : Finset E} (hs : s ∈ B.faces) : IsConedFace K B Z c s
  /-- The empty simplex. -/
  | empty : IsConedFace K B Z c ∅
  /-- The cones from the centres. -/
  | cone {t u s s' : Finset E} (ht : t ∈ K.faces) (hZ : ¬ convexHull ℝ (t : Set E) ⊆ Z) (hu : u ⊂ t)
    (hs : IsConedFace K B Z c s) (hsu : (s : Set E) ⊆ convexHull ℝ (u : Set E))
    (hs' : (s' : Set E) = insert (c t) (s : Set E)) : IsConedFace K B Z c s'

end Published3
