import Canon.Topology.Knot.FiniteType.Goussarov

namespace KnotType

/-- A knot type is an isotopy class of oriented knots.
Catalogue: qt-con-connected-sum-of-knots. -/
theorem knotType_eq_quot_orientedKnot : KnotType = Quot OrientedKnot.Isotopic := rfl

/-- An oriented knot is a class of parametrized knots under reparametrization of degree `1`
(orientation-preserving).
Catalogue: qt-def-knot-as-an-isotopy-equivalence-class. -/
theorem orientedKnot_eq_quot_reparam_one :
    OrientedKnot = Quot (ParametrizedKnot.Reparam 1) := rfl

end KnotType
