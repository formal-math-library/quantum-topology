/-
Simple diagrams in normal position with respect to an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation
import Canon.Surface.Intersection
import Canon.Surface.Multicurve

/-!
# Normal position

A simple diagram on a surface with an ideal triangulation is in normal position with respect to
the triangulation if it meets every edge in as few points as any diagram isotopic to it does:
the number of its points on an edge is the geometric intersection number of the edge and the
diagram (Frohman, Kania-Bartoszynska and Lê).

## Main definitions

* `Surface.IdealTriangulation.IsNormalPosition T α`: the simple diagram `α` is in normal
  position with respect to the ideal triangulation `T`.
-/

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- A subset `α` of a space `S` with an ideal triangulation `T` is *in normal position* with
respect to `T` if it is a simple diagram of `S` (`Surface.IsMulticurve`) and, for every edge `e`
of `T`, the number of points of `α` on the arc of `e` is the geometric intersection number
`i(e, α)` (`Surface.geometricIntersection`) of this arc and `α`.

See more: fkl-unicity p.17
See more: frohman-kb-structure p.6
See more: fkl-unicity p.17
Convention: the triangulation is a `Surface.IdealTriangulation`, ideal triangles glued along sides with a homeomorphism onto `S`, and its edges `e` are the arcs `T.edgeSet e`; it may have sides which are not glued, and then `S` has boundary. The numbers of points and the intersection numbers are taken in `ℕ∞`. -/
def IsNormalPosition (T : IdealTriangulation S F E) (α : Set S) : Prop :=
  IsMulticurve α ∧
    ∀ e : E, (α ∩ T.edgeSet e).encard = geometricIntersection (T.edgeSet e) α

end IdealTriangulation

end Surface
