/-
The orientation signs of the tetrahedra of an ordered triangulation.
-/
import Canon.Manifold.Orientation.LocalSign
import Canon.Ptolemy.Decoration

/-!
# Orientation signs of ordered tetrahedra

The complement of the vertices of an ordered gluing is the interior of the manifold that
truncating the tetrahedra gives. If it is embedded in an oriented 3-manifold each tetrahedron has
a sign: whether the orientation given by the order of its vertices agrees with that of the
manifold.

## Main definitions

* `Ptolemy.HasSigns o g ι ε`: the numbers `ε` are the signs of the tetrahedra.
-/

noncomputable section

open Topology
open scoped Manifold

universe u v

namespace Ptolemy

/-- The point of `ℝ⁴` with sum `1` whose coordinates at the labels `1, 2, 3` are those of `y`. -/
def simplexPoint (y : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  Fin.cons (1 - ∑ i, y i) fun i => y i

/-- The map of a tetrahedron in the coordinates at the labels `1, 2, 3`, extended by the value at
the barycentre. -/
def tetrahedronMap {M : Type u} [TopologicalSpace M] {τ : Type v} (g : TetrahedralGluing τ)
    (ι : C(↥(g.idealVerticesᶜ), M)) (t : τ) (y : EuclideanSpace ℝ (Fin 3)) : M :=
  open scoped Classical in
  if h : simplexPoint y ∈ stdSimplex ℝ (Fin 4) ∧ ∀ i, simplexPoint y i ≠ 1 then
    ι ⟨Quot.mk _ ⟨t, ⟨simplexPoint y, h.1⟩⟩, TetrahedralGluing.not_mem_idealVertices g h.2⟩
  else ι (g.centre t)

/-- The numbers `ε` are the signs of the tetrahedra of the ordered gluing `g`, whose complement
of the vertices is embedded in the oriented 3-manifold `M` by `ι` and so oriented: `ε t = 1` where
the orientation of `t` by the order `0, 1, 2, 3` of its vertices (the edges from `0` to `1`, `2`,
`3` forming a positive basis) agrees with that of `M` at the barycentre, and `ε t = -1` where it
is opposite.

See more: gtz-complex-volume-sl p.15
Convention: the truncated manifold is given through its interior, the complement of the vertices, embedded in an oriented manifold that orients it; agreement is read from the local degree at the barycentre, so that the triangulation need only be topological. -/
structure HasSigns {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type u} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) {τ : Type v}
    (g : TetrahedralGluing τ) (ι : C(↥(g.idealVerticesᶜ), M)) (ε : τ → ℤ) : Prop where
  /-- The face pairings preserve the order of the vertices. -/
  isOrdered : g.IsOrdered
  /-- The complement of the vertices lies in the manifold. -/
  isEmbedding : IsEmbedding ι
  /-- `ε t` is the sign of the tetrahedron `t` at its barycentre. -/
  sign : ∀ t, o.HasLocalSign (tetrahedronMap g ι t) (WithLp.toLp 2 fun _ => 1 / 4) (ε t)

end Ptolemy

end
