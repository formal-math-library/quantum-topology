/-
Kitaev's quantum double model of a finite group on a triangulated oriented surface.
-/
import Canon.Triangulation.Simplex
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Kitaev's quantum double model

Kitaev's model attaches to a finite group `G` and a triangulation of a closed oriented surface
with oriented edges a system of qudits, one on each edge, with the elements of `G` as basis states.
A basis state of the whole system is a labelling of the edges by elements of `G`, a lattice gauge
field.  At every vertex the group acts by gauge transformations, and the vertex term of the
Hamiltonian is the average of this action, the projection onto the gauge invariant states; at
every triangle the face term is the projection onto the gauge fields with trivial holonomy around
the triangle.  The Hamiltonian is minus the sum of all these projections.

## Main definitions

* `Quantum.QuantumDouble.act`, `Quantum.QuantumDouble.gaugeOp`: the action of a group element
  at a vertex on the labellings of the edges, and the operator `L_h(v)` it induces.
* `Quantum.QuantumDouble.vertexTerm`: the vertex term `A(v)`.
* `Quantum.QuantumDouble.holonomy`, `Quantum.QuantumDouble.faceTerm`: the holonomy of a labelling
  around a triangle and the face term `B(f)`.
* `Quantum.quantumDoubleHamiltonian`: the Hamiltonian `-∑ A(v) - ∑ B(f)`.
-/

namespace Quantum

namespace QuantumDouble

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]

/-- The vertex at which an edge starts, for the orientation of the edges recorded by `rev`: the
smaller of the two vertices of the edge `e` when `rev e` is `false`, the larger one when it is
`true`. -/
def tail (rev : T.Simplex 1 → Bool) (e : T.Simplex 1) : Fin T.numVertices :=
  e.vertex (if rev e then 1 else 0)

/-- The vertex at which an edge ends, for the orientation of the edges recorded by `rev`: the
larger of the two vertices of the edge `e` when `rev e` is `false`, the smaller one when it is
`true`. -/
def head (rev : T.Simplex 1 → Bool) (e : T.Simplex 1) : Fin T.numVertices :=
  e.vertex (if rev e then 0 else 1)

/-- The gauge transformation by the group element `h` at the vertex `v`, on the labellings of the
edges by elements of `G`: the label `g` of an edge that starts at `v` becomes `h * g`, the label
`g` of an edge that ends at `v` becomes `g * h⁻¹`, and the labels of the other edges are kept. -/
def act (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G) (x : T.Simplex 1 → G) :
    T.Simplex 1 → G :=
  fun e => if v = tail rev e then h * x e else if v = head rev e then x e * h⁻¹ else x e

/-- The element of `G` read on the edge `e` by a traveller who enters it at the vertex `a`, for
the labelling `x`: the label of `e` when `a` is the vertex where `e` starts, so that the edge is
run through along its orientation, and the inverse of the label otherwise. -/
def transport (rev : T.Simplex 1 → Bool) (x : T.Simplex 1 → G) (e : T.Simplex 1)
    (a : Fin T.numVertices) : G :=
  if a = tail rev e then x e else (x e)⁻¹

/-- The holonomy of the labelling `x` around the triangle `f`: the product, in the order of
travel, of the elements read on the three edges of `f` by a traveller who goes once around `f`
from its smallest vertex, in the direction given by the orientation `o`.  With the vertices
`v₀ < v₁ < v₂` of `f`, the traveller goes `v₀, v₁, v₂, v₀` when the sign of `f` is `1` and
`v₀, v₂, v₁, v₀` when it is `-1`. -/
def holonomy (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (x : T.Simplex 1 → G)
    (f : T.Simplex 2) : G :=
  if o.sign f = 1 then
    transport rev x (f.edge 0 1 (by decide)) (f.vertex 0) *
      transport rev x (f.edge 1 2 (by decide)) (f.vertex 1) *
      transport rev x (f.edge 0 2 (by decide)) (f.vertex 2)
  else
    transport rev x (f.edge 0 2 (by decide)) (f.vertex 0) *
      transport rev x (f.edge 1 2 (by decide)) (f.vertex 2) *
      transport rev x (f.edge 0 1 (by decide)) (f.vertex 1)

variable [Fintype G] [DecidableEq G]

/-- The operator `L_h(v)` of the gauge transformation by `h` at the vertex `v`: it sends the basis
vector of a labelling `x` of the edges to the basis vector of the labelling `act rev v h x`. Its
matrix in the basis of labellings has the entry `1` at `(y, x)` when `y = act rev v h x` and
`0` elsewhere. -/
noncomputable def gaugeOp (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G) :
    EuclideanSpace ℂ (T.Simplex 1 → G) →L[ℂ] EuclideanSpace ℂ (T.Simplex 1 → G) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.of fun y x : T.Simplex 1 → G => if y = act rev v h x then 1 else 0)

/-- The vertex term `A(v) = |G|⁻¹ ∑_h L_h(v)` of the quantum double model: the average over the
group of the gauge transformations at the vertex `v`. -/
noncomputable def vertexTerm (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) :
    EuclideanSpace ℂ (T.Simplex 1 → G) →L[ℂ] EuclideanSpace ℂ (T.Simplex 1 → G) :=
  (Fintype.card G : ℂ)⁻¹ • ∑ h : G, gaugeOp rev v h

/-- The face term `B(f)` of the quantum double model: the diagonal operator that fixes the basis
vector of a labelling whose holonomy around the triangle `f` is the identity of `G`, and kills
the basis vectors of the other labellings. -/
noncomputable def faceTerm (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (f : T.Simplex 2) :
    EuclideanSpace ℂ (T.Simplex 1 → G) →L[ℂ] EuclideanSpace ℂ (T.Simplex 1 → G) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun x : T.Simplex 1 → G => if holonomy o rev x f = 1 then 1 else 0)

end QuantumDouble

variable {X : Type*} [TopologicalSpace X]

/-- The Hamiltonian `H = -∑_v A(v) - ∑_f B(f)` of **Kitaev's quantum double model** of the finite
group `G` on the triangulation `T`, oriented by `o`, whose edges are oriented as recorded by
`rev`.  The system has one qudit on each edge of `T`, with the elements of `G` as basis states,
so its Hilbert space `EuclideanSpace ℂ (T.Simplex 1 → G)` is the tensor product of one copy of
`ℂ[G]` for each edge, and the labellings `x` of the edges by elements of `G` index an orthonormal
basis.  The sums run over all vertices `v` and all triangles `f` of `T`.  The vertex term `A(v)`
is the average over `h` in `G` of the operators `L_h(v)`, where `L_h(v)` multiplies the label of
each edge starting at `v` by `h` on the left, multiplies the label of each edge ending at `v` by
`h⁻¹` on the right, and does nothing to the other edges.  The face term `B(f)` is the projection
onto the span of the labellings whose holonomy around `f` is trivial; the holonomy is the
product of the labels met on the way around `f`, starting at a vertex of `f` and going in the
direction of the orientation, a label being inverted when its edge is run through backwards.

See more: standard textbooks
Convention: the edge with vertices `a < b` runs from `a` to `b` when `rev` is `false` on it and from `b` to `a` when `true`; the way around a triangle starts at its smallest vertex and follows the vertex order when its sign for `o` is `1`, the reverse when `-1`; the formula only uses the vertices, edges and triangles of `T`, so the triangulated space is any space with an orientation of its triangles, a closed oriented surface in the source. -/
noncomputable def quantumDoubleHamiltonian (T : TriangulationB X) (o : T.Orientation 2)
    (rev : T.Simplex 1 → Bool) (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    EuclideanSpace ℂ (T.Simplex 1 → G) →L[ℂ] EuclideanSpace ℂ (T.Simplex 1 → G) :=
  -(∑ v : Fin T.numVertices, QuantumDouble.vertexTerm rev v) -
    ∑ f : T.Simplex 2, QuantumDouble.faceTerm o rev f

end Quantum
