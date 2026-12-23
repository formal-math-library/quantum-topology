/-
Diagrams without directions of framed links without orientation.
-/
import Canon.Diagram.BlackboardDiagram

/-!
# Unoriented blackboard diagrams

A link diagram without directions on its components, taken with the blackboard framing, is a
picture of a framed link without orientation: of every framed link whose oriented diagram, for some
choice of directions, it is.

## Main definitions

* `Published3.IsUnorientedBlackboardDiagramOf P L`: this relation between the code `P` of a diagram
  and the framed link `L` in `ℝ³`.
-/

namespace Published3

/-- The code `P` of a link diagram, which carries no directions, is a **diagram of the unoriented
framed link** given by `L`: for some choice `o` of directions of the components of the code, the
oriented code `(P, o)` is a diagram of the framed link `L` whose blackboard framing is the framing
of `L`, for some matching `e` between the components of the code and those of `L`.

See more: cdm-vassiliev-book p.33
Convention: the framed link is taken in `ℝ³` up to isotopy; it is parametrized, and an unoriented framed link is represented by any choice of the directions of its components. -/
def IsUnorientedBlackboardDiagramOf (P : Diagram.PD) {k : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) : Prop :=
  ∃ (o : P.Orientation) (e : P.Component ≃ Fin k), P.IsBlackboardDiagramOf o L e

end Published3
