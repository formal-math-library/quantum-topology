/-
Complexes of convex polytopes.
-/
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Polytopal complexes

Polytopes in a vector space make up a complex, together with their faces, when any two of them meet
in a common face.

## Main definitions

* `Published3.IsPolytopalComplex P`: the polytopes `P i` and their faces form a complex.
* `Published3.polytopeCells P`: its cells, the faces of the polytopes.
-/

namespace Published3

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The sets `P i` are the polytopes of a **polytopal complex**: each is a polytope, the convex hull
of a nonempty finite set, and any two of them meet in a face of both.  A face of a polytope is the
set of the points of it at which some linear functional is largest; the empty set and the polytope
itself are faces.

See more: standard notion (Gallier, Notes on Convex Sets, Polytopes, Polyhedra, Combinatorial Topology, Voronoi
Diagrams and Delaunay Triangulations, arXiv:0805.0292, Definition 6.8; Adiprasito, Benedetti,
Barycentric subdivisions of convex complexes are collapsible, arXiv:1709.07930)
See more: brady-mccammond-braids-posets-orthoschemes p.4
Convention: functionals are continuous; a complex can have infinitely many polytopes; it is given by some of its polytopes, whose faces are the others. -/
structure IsPolytopalComplex (P : ι → Set E) : Prop where
  /-- Each member is a polytope. -/
  isPolytope i : ∃ s : Finset E, s.Nonempty ∧ P i = convexHull ℝ s
  /-- The intersection of two polytopes is a face of each. -/
  isExposed_inter i j : IsExposed ℝ (P i) (P i ∩ P j)

/-- The **cells** of the complex of the polytopes `P i`: the nonempty faces of the polytopes.  With
the order by inclusion they are the face poset of the complex.

See more: brady-mccammond-braids-posets-orthoschemes p.5 -/
def polytopeCells (P : ι → Set E) : Set (Set E) :=
  {F | F.Nonempty ∧ ∃ i, IsExposed ℝ (P i) F}

end Published3
