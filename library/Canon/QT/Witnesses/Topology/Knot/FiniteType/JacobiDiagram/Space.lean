import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space.Sanity


noncomputable section

open JacobiDiagram JacobiDiagram.Sanity

namespace QT.Witnesses.Topology.Knot.FiniteType.JacobiDiagram.Space

def circ : Fin Circ.circles ⊕ Fin Circ.arcs := .inl ⟨0, by decide⟩

def oneChordCircle : JacobiDiagram Circ Empty :=
  chordCD.toJacobiDiagram circ

theorem oneChordCircle_spec : oneChordCircle.degree = 1 ∧
    (∀ e ∈ oneChordCircle.ends, e.isInner = false) ∧ oneChordCircle.IsBoundaryConnected :=
  toJacobiDiagram_test chordCD circ

theorem oneChordCircle_ends :
    oneChordCircle.ends = {HalfEdge.foot circ 0, HalfEdge.foot circ 1} := by
  decide

end QT.Witnesses.Topology.Knot.FiniteType.JacobiDiagram.Space
