import Canon.Topology.Knot.FiniteType.LieWeightSystem.Super
import Canon.Topology.Knot.FiniteType.ChordDiagram.Primitive

noncomputable section


structure MetrizedRep (F : Type) [Field F] : Type 1 where
  L : Type
  [lieRing : LieRing L]
  [lieAlgebra : LieAlgebra F L]
  [finiteDimensionalL : FiniteDimensional F L]
  B : LinearMap.BilinForm F L
  hB : B.Nondegenerate
  hBs : B.IsSymm
  hBi : B.lieInvariant L
  V : Type
  [addCommGroup : AddCommGroup V]
  [module : Module F V]
  [finiteDimensional : FiniteDimensional F V]
  [lieRingModule : LieRingModule L V]
  [lieModule : LieModule F L V]

attribute [instance] MetrizedRep.lieRing MetrizedRep.lieAlgebra MetrizedRep.addCommGroup
  MetrizedRep.module MetrizedRep.finiteDimensional MetrizedRep.lieRingModule MetrizedRep.lieModule

def MetrizedRep.repWeight {F : Type} [Field F] (R : MetrizedRep F) : ChordDiagram → F := fun C =>
  have := R.finiteDimensionalL
  LinearMap.trace F R.V (UniversalEnvelopingAlgebra.lift F (LieModule.toEnd F R.L R.V)
    ((Quot.out C).lieWeight R.B R.hB R.hBs R.hBi (Module.finBasis F R.L)))

def lieWeightSpan (F : Type) [Field F] (m : ℕ) : Submodule F (ChordDiagram → F) :=
  Submodule.span F (Set.range fun R : MetrizedRep F =>
    ChordDiagram.degreeIndicator F m * ChordDiagram.deframeWeight R.repWeight)

end
