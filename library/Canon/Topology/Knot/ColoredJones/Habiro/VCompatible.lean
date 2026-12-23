import Canon.Topology.Knot.ColoredJones.Habiro


noncomputable section

open PowerSeries

namespace QuantumSl2

class VCompatible (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [Algebra ℚ⟦X⟧ B]
    (vA : Aˣ) : Prop where
  map_v : algebraMap A B vA = algebraMap ℚ⟦X⟧ B vUnit

end QuantumSl2

end
