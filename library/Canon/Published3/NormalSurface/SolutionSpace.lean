/-
The normal surface solution space of an ideal triangulation.
-/
import Canon.ThreeDIndex.NormalSurface
import Mathlib.Algebra.Module.Submodule.Defs

/-!
# The normal surface solution space

In a triangulation with `n` tetrahedra there are `7 n` types of normal discs: in each tetrahedron
four types of triangles, which cut off a vertex, and three types of quadrilaterals, which separate
two opposite edges.  The numbers of discs of a normal surface solve the matching equations: the arcs
of its discs on the two sides of a face are equally many around each corner.  The solutions form the
normal surface solution space.  It is spanned by one element for each tetrahedron and one for each
edge of the triangulation.

## Main definitions

* `Published3.DiscWeights`: weights on the types of normal discs.
* `Published3.DiscWeights.arcs`, `Published3.DiscWeights.points`: the numbers of arcs around a
  corner of a face and of points on an edge.
* `Published3.solutionSpace`: the solutions of the matching equations.
* `Published3.vertexLinks`: copies of the vertex links.
* `Published3.solutionClass`: the solution with given coefficients at the tetrahedra and the edges.
-/

noncomputable section

open Finset TuraevViro

namespace Published3

variable {M : Type*} [TopologicalSpace M]

/-- A **weight for each type of normal discs** of the triangulation: for the triangles that cut off
a vertex of a tetrahedron and for the quadrilaterals that miss a pair of opposite edges. -/
abbrev DiscWeights (T : GluedTetrahedra M) (R : Type*) : Type _ :=
  T.Tet → Fin 4 ⊕ Fin 3 → R

namespace DiscWeights

variable {T : GluedTetrahedra M} {R : Type*}

/-- The number of **normal arcs around the corner** `c` of the face opposite to the vertex `b` of
the tetrahedron `t`: one for each triangle that cuts off `c` and one for each quadrilateral that
separates `b` and `c` from the other two vertices.

See more: lackenby-algorithms-3-manifold-theory p.13
Convention: `b` and `c` are different vertices; the discs are counted by their weights. -/
def arcs [Add R] (x : DiscWeights T R) (t : T.Tet) (b c : Fin 4) : R :=
  x t (.inl c) + x t (.inr (GluedTetrahedra.pairType b c))

/-- The number of **points on the edge** `s` of the tetrahedron `t` in which normal discs of `t`
meet it: one for each triangle at an end of `s` and one for each quadrilateral of the two types
that do not miss `s`.

See more: hass-lagarias-pippenger-complexity p.23
Convention: the discs are counted by their weights. -/
def points [AddCommMonoid R] (x : DiscWeights T R) (t : T.Tet) (s : TetEdge) : R :=
  ∑ a ∈ s.1, x t (.inl a) + ∑ j with j ≠ s.parameterIndex, x t (.inr j)

end DiscWeights

variable (T : GluedTetrahedra M) (R : Type*)

/-- The **normal surface solution space** `C(M; T)`: the weights on the types of normal discs that
satisfy the matching equations.  For each face and each of its three corners, the tetrahedra on the
two sides of the face have equally many arcs around that corner.

See more: ghrs-1-efficient-triangulations p.8
See more: lackenby-algorithms-3-manifold-theory p.13
Convention: real weights in the first source and natural numbers in the second; here in any semiring. -/
def solutionSpace [Semiring R] : Submodule R (DiscWeights T R) where
  carrier := {x | ∀ f c, c ≠ (T.side (f, false)).2 →
    x.arcs (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f c) =
      x.arcs (T.side (f, false)).1 (T.side (f, false)).2 c}
  zero_mem' _ _ _ := rfl
  add_mem' {x y} hx hy f c h := by
    simp only [DiscWeights.arcs, Pi.add_apply] at hx hy ⊢
    rw [add_add_add_comm, hx f c h, hy f c h, add_add_add_comm]
  smul_mem' r x hx f c h := by
    simp only [DiscWeights.arcs, Pi.smul_apply, ← smul_add] at hx ⊢
    rw [hx f c h]

variable {T R}

/-- The sum of `n h` copies of the **vertex link** at each cusp `h`: weight `n h` on every triangle
that cuts off a vertex at `h`, and no quadrilaterals.

See more: ghrs-1-efficient-triangulations p.13 -/
def vertexLinks [Zero R] (n : T.Cusp → R) : DiscWeights T R := fun t =>
  Sum.elim (fun a => n (T.cuspAt t a)) 0

variable [Ring R]

open Classical in
/-- The element of the solution space of a tetrahedron: each triangle in it with coefficient `1` and
each quadrilateral in it with coefficient `-1`. -/
def tetrahedralSolution (t : T.Tet) : DiscWeights T R := fun u =>
  if u = t then Sum.elim 1 (-1) else 0

open Classical in
/-- The element of the solution space of an edge `e`: each triangle with the number of its corners
on `e` and each quadrilateral with minus the number of edges that it misses and that form `e`. -/
def edgeSolution (e : T.Edge) : DiscWeights T R := fun t =>
  Sum.elim (fun a => (#{s : TetEdge | T.edge t s = e ∧ a ∈ s.1} : R))
    fun j => -(T.edgeCount e t j : R)

/-- The **normal surface solution class** `W_{w,z}`: the sum of the elements of the tetrahedra with
the coefficients `w` and of the elements of the edges with the coefficients `z`.

See more: ghrs-1-efficient-triangulations p.12
See more: ghrs-1-efficient-triangulations p.13
Convention: a triangle that meets an edge of the triangulation several times has their number as its coefficient in the element of that edge, as the matching equations require. -/
def solutionClass (w : T.Tet → R) (z : T.Edge → R) : DiscWeights T R :=
  ∑ t, w t • tetrahedralSolution t + ∑ e, z e • edgeSolution e

end Published3

end
