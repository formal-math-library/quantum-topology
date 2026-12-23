/-
Decorated ideal triangulations: ideal triangulations with a distinguished corner in every
triangle.
-/
import Canon.Surface.IdealTriangulation

/-!
# Decorated ideal triangulations

Kashaev's quantization of Teichmüller space is written in coordinates attached to the triangles
of an ideal triangulation, and these coordinates need one corner of every triangle to be
singled out.  An ideal triangulation with such a choice is called decorated.

## Main definitions

* `DecoratedIdealTriangulation S F E`: the decorated ideal triangulations of `S` with faces
  indexed by `F` and edges by `E`.
-/

open Surface

/-- A *decorated ideal triangulation* of a punctured surface `S`, with faces indexed by `F` and
edges by `E`: an ideal triangulation of `S` (`Surface.IdealTriangulation`) in which every
triangle comes with one of its three corners, its *distinguished corner*.  The corners of the
face `f` are its three ideal vertices `0, 1, 2`, the vertex `k` being the one at which the side
`k` starts and the side `k + 2` ends, and `corner f` is the distinguished one.  The type
`DecoratedIdealTriangulation S F E` is the set of all decorated ideal triangulations of `S`
with these index sets.

See more: kashaev-quantization-teichmuller p.4
Convention: as for `Surface.IdealTriangulation`, the faces and edges are numbered, unglued sides are allowed and the surface need not be connected; the source's punctured surfaces are the connected ones whose triangulations have no boundary edge. -/
structure DecoratedIdealTriangulation (S : Type*) [TopologicalSpace S] (F : Type*) (E : Type*)
    extends IdealTriangulation S F E where
  /-- The distinguished corner of the face `f`: one of its three ideal vertices. -/
  corner : F → Fin 3
