/-
The boundary matrices of the simplicial chain complex of a triangulated space with coefficients
twisted by a representation of the fundamental group.
-/
import Canon.Triangulation.Simplex
import Canon.Lemmas.Triangulation.Realization
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Twisted simplicial boundary matrices

Let `X` be a space with a finite triangulation `T`, a base point `x₀` and a representation
`ρ : π₁(X, x₀) → GL(k, F)` over a field `F`.  The simplicial chain complex of the universal
covering of `X`, tensored over the group ring of `π₁(X, x₀)` with `F ^ k`, is a complex of finite
dimensional vector spaces.  A lift of every simplex to the universal covering makes it a based
complex: its chain space in degree `n` has the basis `s ⊗ eᵢ`, for the `n`-simplices `s` of `T`
and the standard basis vectors `eᵢ` of `F ^ k`.

Lifts are given here without constructing the covering.  A point of the universal covering over
a point `x` is a homotopy class of paths from `x₀` to `x`; a family `γ` of such classes, one for
each point of `X`, lifts every simplex through the chosen point over its least vertex, so that
only the classes at the vertices matter.  Two lifts of a simplex differ by a deck transformation,
that is, by an element of `π₁(X, x₀)`: the face of the lifted simplex `s` opposite its least
vertex `a` is the chosen lift of that face moved by the class of the loop that runs along `γ a`,
along the edge of `s` from `a` to the next vertex `b`, and back along `γ b`.

## Main definitions

* `TriangulationB.vertex`, `TriangulationB.edgePath`: the vertices and edges of a triangulation as
  points and paths of the triangulated space.
* `TriangulationB.edgeLoop T γ v w`: the class in `π₁(X, x₀)` of the loop along the edge from `v`
  to `w`, closed up by the paths `γ`.
* `TriangulationB.twistedBoundary T ρ γ n`: the matrix of the boundary operator from `(n + 1)`-chains
  to `n`-chains of the twisted complex, in the bases given by the lifts `γ`.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The vertex `v` of the triangulation, as a point of the triangulated space: the image, under
the homeomorphism of the triangulation, of the `v`-th vertex of the geometric realisation, which
is the `v`-th basis vector. -/
noncomputable def vertex (v : Fin T.numVertices) : X :=
  T.toHomeomorph (T.complex.vertex v)

/-- The straight segment between two vertices that span a face of the complex lies in the
geometric realisation. -/
theorem segment_vertex_mem_realization {v w : Fin T.numVertices}
    (h : {v, w} ∈ T.complex.faces) (t : unitInterval) :
    (1 - (t : ℝ)) • (T.complex.vertex v : Fin T.numVertices → ℝ) +
      (t : ℝ) • (T.complex.vertex w : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization := by
  rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
  exact AbstractSimplicialComplex.closedFace_subset_realization T.complex h
    (AbstractSimplicialComplex.convex_closedFace {v, w}
      (AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self v {w}))
      (AbstractSimplicialComplex.single_mem_closedFace
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _))

/-- The edge of the triangulation from the vertex `v` to the vertex `w`, as a path in the
triangulated space: the image of the straight path between the two vertices of the geometric
realisation, run at constant speed.  It needs `{v, w}` to be a face of the complex; for `v = w`
it is the constant path. -/
noncomputable def edgePath {v w : Fin T.numVertices} (h : {v, w} ∈ T.complex.faces) :
    Path (T.vertex v) (T.vertex w) :=
  (T.complex.linePath (T.complex.vertex v) (T.complex.vertex w)
    (T.segment_vertex_mem_realization h)).map T.toHomeomorph.continuous

variable {x₀ : X}

/-- The class in `π₁(X, x₀)` of the edge from `v` to `w`, with respect to a family `γ` of
homotopy classes of paths from the base point `x₀` to the points of `X`: the class of the loop
that runs along the path `γ` to the vertex `v`, then along the edge from `v` to `w`, then back
along the path `γ` to the vertex `w`.  It is `1` when `v = w`, and it is set to `1` when
`{v, w}` is not a face of the complex. -/
noncomputable def edgeLoop (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
    (v w : Fin T.numVertices) : FundamentalGroup X x₀ :=
  open Classical in
  if h : {v, w} ∈ T.complex.faces then
    FundamentalGroup.fromPath
      (((γ (T.vertex v)).trans (Path.Homotopic.Quotient.mk (T.edgePath h))).trans
        (γ (T.vertex w)).symm)
  else 1

/-- The matrix of the boundary operator `∂ : C_{n+1} → C_n` of the simplicial chain complex of
the triangulated space `X` with coefficients twisted by the representation
`ρ : π₁(X, x₀) → GL(k, F)`, that is, of the complex `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k` for the
universal covering `X̃`, in the bases given by lifts of the simplices
(`twistedBoundary_eq_toMatrix`; `exists_loop_twistedBoundary_eq_sum` writes the lifts out).

Rows are indexed by the pairs `(p, i)` of an `n`-simplex `p` and `i < k`, columns by the pairs
`(q, j)` of an `(n + 1)`-simplex `q` and `j < k`.  With `q ⊗ u` the chain with coefficient vector
`u` on the lifted simplex `q`, the matrix says

`∂ (q ⊗ u) = ∑ᵥ (-1) ^ (position of v in q) • (q ∖ {v}) ⊗ ρ (g_v) u`,

summed over the vertices `v` of `q`, counted from `0` in increasing order; `g_v` is the class
`TriangulationB.edgeLoop T γ a b` of the edge from the least vertex `a` of `q` to the least vertex
`b` of the face `q ∖ {v}`, which is `1` unless `v` is the least vertex of `q`.

The family `γ` of classes of paths from the base point encodes the lifts: `γ x` is a point of
the universal covering over `x`, and a simplex is lifted through the point over its least vertex.

The coefficient field is any field; a representation into `GL(k, R[H])`, `H` a free abelian
group and `R[H]` a domain, gives the case `F = Q(R[H])` of the reference.  A target simplex gives
a block of rows and a source simplex a block of columns, as for matrices that act on column
vectors, and a group element gives its `k × k` matrix as it stands, without transposing.

See more: friedl-vidussi-survey-twisted-alexander p.3
See more: friedl-vidussi-survey-twisted-alexander p.4
Convention: cells are the simplices of a finite triangulation of any space `X`; `F` is any field; rows are targets, columns sources, blocks untransposed; lifts are path classes to least vertices; Mathlib's π₁ product `p * q` runs `q` first, so `ρ g = α (g⁻¹)` for `α` on the path-order group. -/
noncomputable def twistedBoundary {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    Matrix (T.Simplex n × Fin k) (T.Simplex n.succ × Fin k) F :=
  fun p q => ∑ v ∈ q.1.1, if q.1.1.erase v = p.1.1 then
    (-1) ^ (q.1.1.filter (· < v)).card *
      (ρ (T.edgeLoop γ (q.1.vertex 0) (p.1.vertex 0)) : Matrix (Fin k) (Fin k) F) p.2 q.2
  else 0

end TriangulationB
