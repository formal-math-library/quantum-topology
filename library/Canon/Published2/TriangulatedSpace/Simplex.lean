import Canon.Triangulation.Simplex

/-!
# The simplices of a triangulated space as maps

A triangulation `T` of a space `X` is a homeomorphism onto `X` from the geometric realisation of a
simplicial complex.  Restricted to a closed simplex of the realisation it is the characteristic map
of that simplex.  A list of vertices of the simplex, in any order and with repetitions, spans a
linear singular simplex of `X`.

## Main definitions

* `Published2.TriangulatedSpace.characteristicMap T hs`: the characteristic map of the simplex with
  vertex set `s`.
* `Published2.TriangulatedSpace.linearSimplex T hs v hv`: the linear singular simplex
  `[v 0, …, v n]`.
-/

open AbstractSimplicialComplex

noncomputable section

namespace Published2.TriangulatedSpace

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {s : Finset (Fin T.numVertices)}

/-- The **characteristic map** of the simplex with vertex set `s` of a triangulated space `X`: the
map to `X` from the closed simplex that `s` spans in the geometric realisation, which is the
restriction of the homeomorphism of the triangulation.

See more: standard notion (Friedl, Algebraic Topology I–VI, §61.3, Definition of characteristic map) -/
def characteristicMap (hs : s ∈ T.complex.faces) : C(closedFace s, X) where
  toFun x := T.toHomeomorph ⟨x, Set.mem_biUnion hs x.2⟩
  continuous_toFun := by fun_prop

/-- The **linear singular simplex** `[v 0, …, v n]` of a triangulated space `X`, for vertices
`v 0, …, v n` of one simplex `s`: the singular simplex of `X` which carries the point of the
standard simplex with barycentric coordinates `t 0, …, t n` to the point `t 0 v 0 + ⋯ + t n v n`
of `s`.

See more: Gathmann, Algebraic Topology of Smooth Manifolds, Chapter 8 -/
def linearSimplex (hs : s ∈ T.complex.faces) {n : ℕ} (v : Fin (n + 1) → Fin T.numVertices)
    (hv : ∀ i, v i ∈ s) : C(stdSimplex ℝ (Fin (n + 1)), X) :=
  (characteristicMap T hs).comp
    { toFun := fun t => ⟨stdSimplex.map v t, map_mem_closedFace v hv t⟩
      continuous_toFun :=
        .subtype_mk (continuous_subtype_val.comp (stdSimplex.continuous_map v)) _ }

end Published2.TriangulatedSpace
