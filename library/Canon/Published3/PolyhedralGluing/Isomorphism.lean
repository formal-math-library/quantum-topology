/-
Isomorphisms of gluings of polyhedra with boundary patterns.
-/
import Canon.Published3.PolyhedralGluing.Pattern

/-!
# Isomorphisms of gluings of polyhedra

* `Published3.PatternedGluing.IsIsomorphism`: a bijection of the darts is an isomorphism of gluings
  of polyhedra with boundary patterns.
-/

namespace Published3

/-- The bijection `e` of the darts is an **isomorphism** from the gluing of polyhedra `P` to the
gluing of polyhedra `P'`, both with a boundary pattern. It carries the faces, edges and polyhedra of
`P` to those of `P'`, preserves the orientation and the identifications of the faces, and carries
the boundary pattern of `P` to that of `P'`.

See more: standard notion (P. Lienhardt, N-dimensional generalized combinatorial maps and cellular quasi-manifolds, 1994)
Convention: isomorphisms preserve the orientation. -/
structure PatternedGluing.IsIsomorphism {D D' : Type*} [Finite D] [Finite D']
    (P : PatternedGluing D) (P' : PatternedGluing D') (e : D ≃ D') : Prop where
  next (d : D) : P'.next (e d) = e (P.next d)
  flip (d : D) : P'.flip (e d) = e (P.flip d)
  glue (d : D) : P'.glue (e d) = e (P.glue d)
  mem_pattern_iff (d : D) : e d ∈ P'.pattern ↔ d ∈ P.pattern
  mem_patternVertices_iff (d : D) :
    P'.vertexOf (e d) ∈ P'.patternVertices ↔ P.vertexOf d ∈ P.patternVertices

end Published3
