import Canon.Topology.Knot.FiniteType.JacobiDiagram.TransportKit

namespace JacobiDiagram.TransportKitSanity

open JacobiDiagram

theorem isDiagramMap_id_strut :
    IsDiagramMap (id : HalfEdge (.twist 0) Unit → HalfEdge (.twist 0) Unit) strut where
  injOn := Function.injective_id.injOn
  inner v := ⟨v, 0, fun k => by simp⟩
  not_inner _ _ h := h

end JacobiDiagram.TransportKitSanity
