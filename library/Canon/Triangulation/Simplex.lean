/-
The simplices of a triangulation, by dimension, in their vertex order, and orientations.
-/
import Canon.Lemmas.Triangulation.StdSimplexMap
import Canon.Triangulation.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Simplices and orientations of a triangulation

The simplices of dimension `d` of a triangulation are the faces of its complex with `d + 1`
vertices.  They form a finite type, which indexes chains, colourings and state sums.  The vertices
of a triangulation `T` are the numbers `0, …, T.numVertices - 1`, so they are totally ordered, and
every simplex of `T` has its vertices in increasing order.

## Main definitions

* `TriangulationB.Simplex T d`: the type of the `d`-dimensional simplices of `T`.
* `TriangulationB.Simplex.vertex`, `TriangulationB.Simplex.edge`, `TriangulationB.Simplex.face`: the
  vertices of a simplex in increasing order, the edges joining them, and its faces.
* `TriangulationB.Simplex.toSingular`: the simplex as a singular simplex of the triangulated space,
  affine in the vertex order.
* `TriangulationB.Orientation T d`: an orientation of the `d`-dimensional triangulation `T`, given
  by the signs `ε(Δ) = ±1` that compare the vertex order of each `d`-simplex with the orientation.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X]

/-- The simplices of dimension `d` of the triangulation `T`: the faces of its complex that have
`d + 1` vertices, each given by its set of vertices. -/
abbrev Simplex (T : TriangulationB X) (d : ℕ) : Type :=
  {s : Finset (Fin T.numVertices) // s ∈ T.complex.faces ∧ s.card = d + 1}

/-- A triangulation has finitely many simplices of each dimension. -/
noncomputable instance Simplex.instFintype (T : TriangulationB X) (d : ℕ) : Fintype (T.Simplex d) :=
  Fintype.ofFinite _

namespace Simplex

variable {T : TriangulationB X} {d : ℕ}

/-- The vertices of a `d`-simplex in increasing order: `s.vertex 0 < s.vertex 1 < ⋯`. -/
def vertex (s : T.Simplex d) : Fin (d + 1) ↪o Fin T.numVertices :=
  s.1.orderEmbOfFin s.2.2

/-- The edge of the simplex `s` that joins its `i`-th vertex to its `j`-th vertex, for `i < j`
in the vertex order of `s`. -/
def edge (s : T.Simplex d) (i j : Fin (d + 1)) (h : i < j) : T.Simplex 1 :=
  ⟨{s.vertex i, s.vertex j},
    (T.complex.isRelLowerSet_faces s.2.1).2
      (Finset.insert_subset (Finset.orderEmbOfFin_mem _ _ _)
        (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _)))
      (Finset.insert_nonempty _ _),
    Finset.card_pair (s.vertex.strictMono h).ne⟩

/-- The `i`-th face of a `(d + 1)`-simplex: the `d`-simplex left when the `i`-th vertex, in
increasing order, is removed. -/
def face (s : T.Simplex (d + 1)) (i : Fin (d + 2)) : T.Simplex d :=
  ⟨s.1.erase (s.vertex i),
    (T.complex.isRelLowerSet_faces s.2.1).2 (Finset.erase_subset _ _)
      (Finset.card_pos.1 (lt_of_lt_of_eq (Nat.succ_pos d)
        (((Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s.1 s.2.2 i)).trans
          (congrArg (· - 1) s.2.2)).symm))),
    (Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s.1 s.2.2 i)).trans
      (congrArg (· - 1) s.2.2)⟩

/-- The simplex `s` as a singular simplex of the triangulated space: the point of the standard
simplex with barycentric coordinates `x 0, …, x d` goes to the point of `s` with these
coordinates at the vertices `s.vertex 0 < ⋯ < s.vertex d`. -/
noncomputable def toSingular (s : T.Simplex d) : C(stdSimplex ℝ (Fin (d + 1)), X) where
  toFun x := T.toHomeomorph ⟨stdSimplex.map s.vertex x,
    T.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) x⟩
  continuous_toFun := T.toHomeomorph.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.comp (stdSimplex.continuous_map _)) _)

end Simplex

/-- An **orientation** of the `d`-dimensional triangulation `T`, in combinatorial form: a sign
`sign Δ = ±1` for every `d`-simplex `Δ`, equal to `1` when the increasing order of the vertices
of `Δ` agrees with the orientation and to `-1` when it does not, such that the simplices fit
together: for every face `t` of `T`, the sum of `(-1) ^ i * sign Δ`, over the `d`-simplices `Δ`
and the indices `i` for which removing the `i`-th vertex of `Δ` leaves `t`, is zero.  In other
words the chain `∑ sign Δ • Δ` of the ordered simplicial chain complex is a cycle.

When every `(d - 1)`-simplex is a face of exactly two `d`-simplices, as in a triangulated closed
`d`-manifold, the condition says that these two induce opposite orientations on it, so this is an
orientation of the manifold, with `sign` the function `ε` of the state sum models.  A
triangulation with a `(d - 1)`-simplex on exactly one `d`-simplex, such as a simplex or a
triangulated disc, has no orientation in this sense: the structure is for closed manifolds.

See more: barrett-westbury-pl-invariants p.3
Convention: the orientation of a triangulated closed manifold is recorded by the signs of the top-dimensional simplices relative to the vertex order; when `T` does not triangulate a closed `d`-manifold the structure is a choice of signs making the sum of all `d`-simplices a cycle. -/
structure Orientation (T : TriangulationB X) (d : ℕ) where
  /-- The sign `ε(Δ)` of a `d`-simplex: `1` when its vertex order is positive. -/
  sign : T.Simplex d → ℤˣ
  /-- The signed sum of the `d`-simplices is a cycle. -/
  boundary_eq_zero : ∀ t ∈ T.complex.faces,
    ∑ᶠ s : T.Simplex d, ∑ i : Fin (d + 1),
      (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * (sign s : ℤ) else 0) = 0

end TriangulationB
