import Canon.Skein.CharacterVariety.TwistFlow


noncomputable section

local notation "E²" => EuclideanSpace ℝ (Fin 2)

namespace Skein

variable {S : Type} [TopologicalSpace S] [ChartedSpace E² S]

def nonCentralLocusFamily {ι : Type*} (C : ι → ClosedCurve S) : Set (FlatSU2Moduli S) :=
  ⋂ i, nonCentralLocus (C i)

end Skein
