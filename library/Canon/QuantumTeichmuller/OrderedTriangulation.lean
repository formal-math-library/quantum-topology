/-
Oriented triangulated pseudo 3-manifolds with ordered vertices, and their shape structures.
-/
import Canon.KnotResurgence.CuspLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ordered triangulations and shape structures

An oriented triangulated pseudo 3-manifold, in the sense of the Teichmüller TQFT, is glued from
finitely many tetrahedra with totally ordered vertices by identifying some of their triangular
sides in pairs, the gluings preserving the order of the vertices and reversing the orientations
that the sides receive from their tetrahedra.  Since the order fixes each gluing map, only the
pairing of the sides and the signs of the tetrahedra are recorded.  A shape structure gives
dihedral angles to the edges of the tetrahedra.

## Main definitions

* `QuantumTeichmuller.OrderedTriangulation`: oriented triangulated pseudo 3-manifolds with
  ordered vertices, possibly with boundary.
* `OrderedTriangulation.Face`, `OrderedTriangulation.Edge`: their faces and edges.
* `OrderedTriangulation.IsClosed`, `OrderedTriangulation.IsInternalEdge`.
* `OrderedTriangulation.Shape`, `OrderedTriangulation.Shape.weight`: shape structures and the
  total angles around edges.
-/

noncomputable section

open TuraevViro

namespace QuantumTeichmuller

/-- An **oriented triangulated pseudo 3-manifold** with ordered vertices, possibly with boundary:
finitely many oriented tetrahedra, each with its vertices `0 < 1 < 2 < 3`, some of whose sides
are identified in pairs by the affine maps that preserve the order of the vertices, every such
map reversing the orientations induced on the two sides.

* `sign t` is `1` if the order of the vertices of `t` agrees with its orientation, else `-1`.
  The side `(t, i)`, opposite to the vertex `i`, then has the sign `(-1) ^ i * sign t`, and a
  gluing reverses orientations exactly if it joins sides of opposite signs.
* `partner (t, i)` is the side glued to `(t, i)`, or `(t, i)` itself if that side lies in the
  boundary.

See more: andersen-kashaev-tqft-quantum-teichmuller p.4
See more: andersen-kashaev-tqft-quantum-teichmuller p.9
Convention: the quotient space is left implicit, being determined by these data; the gluing map between the sides opposite to `i` and `i'` sends the `k`-th vertex of the one to the `k`-th vertex of the other; no tetrahedra and several components are allowed. -/
structure OrderedTriangulation where
  /-- The tetrahedra. -/
  Tet : Type
  [fintypeTet : Fintype Tet]
  /-- Whether the order of the vertices agrees with the orientation. -/
  sign : Tet → ℤˣ
  /-- The side glued to a side, the side itself on the boundary. -/
  partner : Tet × Fin 4 → Tet × Fin 4
  /-- The sides are glued in pairs. -/
  partner_involutive : Function.Involutive partner
  /-- Two sides that are glued have opposite signs. -/
  sign_partner : ∀ s, partner s ≠ s →
    (-1) ^ ((partner s).2 : ℕ) * sign (partner s).1 = -((-1) ^ (s.2 : ℕ) * sign s.1)

namespace OrderedTriangulation

variable (X : OrderedTriangulation)

instance : Fintype X.Tet := X.fintypeTet

/-- The sign of a side of a tetrahedron: `(-1) ^ i * sign t` for the side opposite to the vertex
`i` of `t`.  A side in the boundary is outgoing if its sign is `1` and incoming if it is `-1`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.9 -/
def sideSign (s : X.Tet × Fin 4) : ℤˣ :=
  (-1) ^ (s.2 : ℕ) * X.sign s.1

/-- The triangulation is **closed**: every side is glued to another one, so the boundary is
empty.

See more: andersen-kashaev-tqft-quantum-teichmuller p.11 -/
def IsClosed : Prop :=
  ∀ s, X.partner s ≠ s

/-- The sides in the boundary, that is, the faces of the boundary.

See more: andersen-kashaev-tqft-quantum-teichmuller p.9 -/
abbrev BoundaryFace : Type :=
  {s : X.Tet × Fin 4 // X.partner s = s}

/-- The faces of the triangulation: a glued pair of sides, or a side in the boundary.

See more: andersen-kashaev-tqft-quantum-teichmuller p.4 -/
def Face : Type :=
  Quot fun s s' : X.Tet × Fin 4 => X.partner s = s'

/-- The face carried by the side of `t` opposite to the vertex `i`: the image of the `i`-th
boundary map on `t`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.4 -/
def face (t : X.Tet) (i : Fin 4) : X.Face :=
  Quot.mk _ (t, i)

instance : Finite X.Face :=
  inferInstanceAs (Finite (Quot _))

instance : Fintype X.Face :=
  Fintype.ofFinite _

/-- One gluing step on the edges of the tetrahedra: the edge from the `j`-th to the `k`-th vertex
of a glued side goes to the edge from the `j`-th to the `k`-th vertex of its partner. -/
def EdgeStep (x y : X.Tet × TetEdge) : Prop :=
  ∃ (i : Fin 4) (j k : Fin 3), X.partner (x.1, i) ≠ (x.1, i) ∧
    y.1 = (X.partner (x.1, i)).1 ∧ x.2.1 = {i.succAbove j, i.succAbove k} ∧
    y.2.1 = {(X.partner (x.1, i)).2.succAbove j, (X.partner (x.1, i)).2.succAbove k}

/-- The edges of the triangulation: the edges of its tetrahedra up to the identifications made by
the gluings.

See more: andersen-kashaev-tqft-quantum-teichmuller p.4 -/
def Edge : Type :=
  Quot X.EdgeStep

/-- The edge of the triangulation carried by the edge `s` of the tetrahedron `t`: the natural
projection of the edges of tetrahedra onto the edges.

See more: andersen-kashaev-tqft-quantum-teichmuller p.4 -/
def edge (t : X.Tet) (s : TetEdge) : X.Edge :=
  Quot.mk _ (t, s)

instance : Finite X.Edge :=
  inferInstanceAs (Finite (Quot _))

instance : Fintype X.Edge :=
  Fintype.ofFinite _

/-- An edge is **internal** if it does not lie in the boundary: no edge of a tetrahedron that
forms it lies in a side that is in the boundary.

See more: andersen-kashaev-tqft-quantum-teichmuller p.5 -/
def IsInternalEdge (e : X.Edge) : Prop :=
  ∀ t i s, X.partner (t, i) = (t, i) → i ∉ (s : TetEdge).1 → X.edge t s ≠ e

/-- A **shape structure**: positive dihedral angles of the three pairs of opposite edges of each
tetrahedron, with sum `π` in each.  The pairs are indexed as by `TetEdge.parameterIndex`: `0` for
`01` and `23`, `1` for `02` and `13`, `2` for `03` and `12`.  The source gives a positive angle to
each of the six edges, with sum `π` at each of the four vertices.  Such angles are equal on opposite
edges, so they are the same as the shape structures here
(`OrderedTriangulation.bijOn_shape_dihedralAngles`).

See more: andersen-kashaev-tqft-quantum-teichmuller p.5 -/
structure Shape where
  /-- The dihedral angle at a pair of opposite edges of a tetrahedron. -/
  angle : X.Tet → Fin 3 → ℝ
  /-- The angles are positive. -/
  angle_pos : ∀ t j, 0 < angle t j
  /-- The angles of a tetrahedron sum to `π`. -/
  sum_angle : ∀ t, ∑ j, angle t j = Real.pi

open Classical in
/-- The **weight** of an edge of a shaped triangulation: the sum of the dihedral angles of all
edges of tetrahedra that form it.

See more: andersen-kashaev-tqft-quantum-teichmuller p.5 -/
def Shape.weight {X : OrderedTriangulation} (α : X.Shape) (e : X.Edge) : ℝ :=
  ∑ x : X.Tet × TetEdge, if X.edge x.1 x.2 = e then α.angle x.1 x.2.parameterIndex else 0

end OrderedTriangulation

end QuantumTeichmuller

end
