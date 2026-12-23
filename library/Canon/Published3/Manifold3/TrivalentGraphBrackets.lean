import Canon.Manifold3.FiniteType
import Canon.Manifold3.TrivalentGraphLink

/-!
# Trivalent graphs in the graded pieces of Ohtsuki's filtration

A trivalent graph in the 3-sphere has an attached link, with one component for each edge. The
alternating sum of integral homology spheres that this framed link gives stands for the graph in a
graded piece of Ohtsuki's filtration.

## Main definitions

* `Published3.OhtsukiGradedPiece m`: the graded piece of degree `m` of the filtration.
* `Published3.IsTrivalentGraphBracket G ends marked y`: the element `y` of a graded piece is the
  value at a trivalent graph of the map from graphs to the graded piece.
-/

open Manifold3
open scoped Manifold

noncomputable section

namespace Published3

/-- The graded piece `𝒢_m ℳ` of degree `m` of Ohtsuki's filtration of the rational combinations of
integral homology 3-spheres: the step `m` of the filtration modulo the step `m + 1`. -/
def OhtsukiGradedPiece (m : ℕ) : Type _ :=
  ↥(asFiltration ℚ m) ⧸ (asFiltration ℚ (m + 1)).submoduleOf (asFiltration ℚ m)
deriving AddCommGroup, Module ℚ

/-- The element `y` of the graded piece of degree `m` of Ohtsuki's filtration is the **value at a
trivalent graph** of the map `Õ*_m` from graphs with `m` edges to this graded piece. The graph is
embedded in the 3-sphere with the ribbon neighbourhood `G`; the cyclic orders at its vertices are
given by the matching `ends` of the ends of the edges, and the edges in `marked` have a half twist.
The link attached to the graph has `m` components with framings `+1`, and `y` is the class of the
alternating sum over the sublinks of this framed link.

See more: garoufalidis-ohtsuki-finite-type-3 p.5
See more: garoufalidis-ohtsuki-finite-type-3 p.6
Convention: a relation, because it is a theorem that the value depends on the graph alone and not on its embedding or on the solid tori around its link. -/
def IsTrivalentGraphBracket
    (G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
      (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool) (marked : Fin G.numEdges → Bool) {m : ℕ}
    (y : OhtsukiGradedPiece m) : Prop :=
  ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Knot.Tube L)
    (x : asFiltration ℚ m), G.IsTrivalentGraphLink ends marked T ∧
      IsLinkBracket ℚ
        (M := { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
                orientation := Manifold.sphereOrientation 3 }) T x.1 ∧
      Submodule.Quotient.mk x = y

end Published3
