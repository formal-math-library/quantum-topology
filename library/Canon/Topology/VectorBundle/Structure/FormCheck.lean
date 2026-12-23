import Canon.Topology.VectorBundle.Structure

namespace Bundle.StructureFormCheck

/-- The earlier form of `Bundle.emptyStructure`: its instances left to search. -/
noncomputable def emptyStructure' : StableOrthogonalGroup →ₜ* StableOrthogonalGroup :=
  ContinuousMonoidHom.id _

/-- The types agree by `rfl`. -/
example : (StableOrthogonalGroup →ₜ* StableOrthogonalGroup) =
    @ContinuousMonoidHom StableOrthogonalGroup StableOrthogonalGroup
      Bundle.stableOrthogonalGroupMonoid Bundle.stableOrthogonalGroupMonoid
      Bundle.stableOrthogonalGroupTopology Bundle.stableOrthogonalGroupTopology :=
  rfl

/-- The values agree by `rfl`. -/
example : @emptyStructure' = @Bundle.emptyStructure :=
  rfl

end Bundle.StructureFormCheck
