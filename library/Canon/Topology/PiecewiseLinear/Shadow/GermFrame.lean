/-
Orientations of regions and frames of edge germs in a triangulated simple polyhedron.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

/-!
# Triangulated simple polyhedra

In a triangulated simple polyhedron the edges in three triangles form the singular graph, whose
vertices have valence two, or four at the true vertices, and the regions are swept out by the
triangles across the other edges.  Orientations of all regions at once are signs on the listings
of triangles.  A frame lists the three triangles at each end of each singular edge, in a way that
the planar graphs of the vertices can use.

## Main definitions

* `Geometry.SimplicialComplex.RegionOrientation`: orientations of all regions.
* `Geometry.SimplicialComplex.GermFrame`: frames of the edge germs.
-/

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The singular edges: two distinct points that span an edge in three or more triangles,
infinitely many included. -/
def IsSingularEdge (T : SimplicialComplex ℝ E) (w x : E) : Prop :=
  w ≠ x ∧ 3 ≤ {t | t ∈ T.faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t}.encard

/-- The singular edges at the vertex `w`, by their other ends. -/
def branches (T : SimplicialComplex ℝ E) (w : E) : Set E :=
  {x | T.IsSingularEdge w x}

/-- Two triangles at the vertex `w` lie in one corner: one reaches the other by crossing edges
at `w` that are not singular. -/
def SameCorner (T : SimplicialComplex ℝ E) (w : E) : Finset E → Finset E → Prop :=
  Relation.ReflTransGen fun s t =>
    s ∈ T.faces ∧ t ∈ T.faces ∧ s.card = 3 ∧ t.card = 3 ∧
      ∃ z, s ∩ t = {w, z} ∧ w ≠ z ∧ ¬T.IsSingularEdge w z

/-- An orientation of all regions of a triangulated simple polyhedron: a sign on every listing of
a triangle, multiplied by the sign of a reordering, such that two triangles across an edge that
is not singular orient it oppositely.

Convention: the regions are orientable exactly when there is one; nothing relates the two sides of a singular edge, and tuples that list no triangle get `0`.

See more: standard textbooks -/
@[ext]
structure RegionOrientation (T : SimplicialComplex ℝ E) where
  /-- The sign of a triple of points. -/
  toFun : (Fin 3 → E) → ℤ
  /-- A triple that lists no triangle has sign `0`. -/
  toFun_eq_zero : ∀ v, ¬T.IsOrderedFace v → toFun v = 0
  /-- A listing of a triangle has sign `1` or `-1`. -/
  toFun_eq_one_or : ∀ v, T.IsOrderedFace v → toFun v = 1 ∨ toFun v = -1
  /-- Reordering multiplies the sign by the sign of the permutation. -/
  toFun_comp_perm : ∀ v (π : Equiv.Perm (Fin 3)),
    toFun (v ∘ π) = (Equiv.Perm.sign π : ℤ) * toFun v
  /-- Across an edge that is not singular the induced orientations are opposite. -/
  opposite : ∀ a b x y : E, a ≠ b → ¬T.IsSingularEdge x y → T.IsOrderedFace ![a, x, y] →
    T.IsOrderedFace ![b, x, y] → toFun ![a, x, y] = -toFun ![b, x, y]

/-- The germ that is listed `i`-th from the left at the node `p` of the planar tetrahedral graph:
the node at the other end of its leg. -/
def planarTarget : Fin 4 → Fin 3 → Fin 4 :=
  ![![2, 3, 1], ![0, 3, 2], ![1, 3, 0], ![2, 1, 0]]

/-- A frame of the edge germs of a triangulated simple polyhedron.  For each singular edge `w x`
it lists, in an order of its choice, the third vertices of the three triangles at the germ of
that edge at `w`, and says which of its two ends is the first.  The two germs at a singular vertex of valence
two are listed in opposite orders, corner by corner.  The four at a true vertex are numbered and
listed as the nodes of the planar tetrahedral graph are.

Convention: plain auxiliary labelling: a direction of each edge, an order of sheets at each germ (Hom(1,i⊗j⊗k) needs it); germs at a vertex numbered as its local model drawn in the plane (tetrahedron: nodes 231, 032, 130, 210 of the 6j graph; valence two: j faces 2−j); else arbitrary, other valences free.

See more: standard textbooks -/
structure GermFrame (T : SimplicialComplex ℝ E) where
  /-- The third vertices of the triangles at a germ. -/
  side : E → E → Fin 3 → E
  /-- The first end of an edge is the end `w` with `isFirst w x`. -/
  isFirst : E → E → Prop
  /-- The germs at a vertex of valence two. -/
  pairNumbering : E → Fin 2 → E
  /-- The germs at a vertex of valence four. -/
  quadNumbering : E → Fin 4 → E
  side_spec : ∀ w x, T.IsSingularEdge w x →
    Function.Injective (side w x) ∧
      ∀ y, T.IsOrderedFace ![w, x, y] ↔ y ∈ Set.range (side w x)
  isFirst_spec : ∀ w x, T.IsSingularEdge w x → (isFirst w x ↔ ¬isFirst x w)
  pair_spec : ∀ w, (T.branches w).ncard = 2 →
    Set.range (pairNumbering w) = T.branches w ∧
      ∀ j : Fin 3, T.SameCorner w
        {w, pairNumbering w 0, side w (pairNumbering w 0) j}
        {w, pairNumbering w 1, side w (pairNumbering w 1) j.rev}
  quad_spec : ∀ w, (T.branches w).ncard = 4 →
    Set.range (quadNumbering w) = T.branches w ∧
      ∀ (p q : Fin 4) (i j : Fin 3), planarTarget p i = q → planarTarget q j = p →
        T.SameCorner w
          {w, quadNumbering w p, side w (quadNumbering w p) i}
          {w, quadNumbering w q, side w (quadNumbering w q) j}

end Geometry.SimplicialComplex
