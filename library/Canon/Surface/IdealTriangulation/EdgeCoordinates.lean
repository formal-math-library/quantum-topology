/-
The edge coordinates of a simple diagram relative to an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation
import Canon.Surface.Intersection

/-!
# Edge coordinates

An ideal triangulation of a punctured surface with its edges in a fixed order is a coordinate
datum of the surface.  A simple diagram of the surface has a geometric intersection number with
each edge, and these numbers, one for each edge, are the edge coordinates of the diagram
relative to the datum (Frohman, Kania-Bartoszynska and Lê).

## Main definitions

* `Surface.IdealTriangulation.edgeCoordinates T α`: the edge coordinates of `α` relative to the
  ideal triangulation `T`.
-/

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The *edge coordinates* of a subset `α` of a space `S`, in the source a simple diagram of a
punctured surface, relative to an ideal triangulation `T` of `S` with edges indexed by `E`: the
function `ν(α)` which assigns to each edge `e` the geometric intersection number `I(α, e)`
(`Surface.geometricIntersection`) of `α` and the arc of `e`.  For `E = Fin r` the edges are in
an order, the triangulation is a coordinate datum `(e_1, …, e_r)`, and `ν(α)` is an `r`-tuple.

See more: fkl-dimension-trace p.9
See more: fkl-dimension-trace p.10
See more: fkl-dimension-trace p.9
Convention: the edges may be indexed by any type `E`, where the source has the sequence of the edges of an ordered ideal triangulation, and `α` may be any subset of `S`; the coordinates are taken in `ℕ∞` with the values of `Surface.geometricIntersection`, and a coordinate is `⊤` when no set isotopic to `α` meets an arc isotopic to the edge in finitely many points, a case which the source's simple diagrams do not present. -/
noncomputable def edgeCoordinates (T : IdealTriangulation S F E) (α : Set S) : E → ℕ∞ :=
  fun e => geometricIntersection α (T.edgeSet e)

end IdealTriangulation

end Surface
