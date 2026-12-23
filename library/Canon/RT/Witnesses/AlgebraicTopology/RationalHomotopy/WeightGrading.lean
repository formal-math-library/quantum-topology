import Canon.AlgebraicTopology.RationalHomotopy.WeightGrading
import Canon.AlgebraicTopology.RationalHomotopy.WeightGrading.Sanity

namespace RT.Witnesses.AlgebraicTopology.RationalHomotopy.WeightGrading

open WeightGradingModels

/-- `y ↦ 0` and `y ↦ ds` are distinct homotopic maps `Λ(y) → Ω(Δ¹)`. -/
theorem isHomotopic_zeroMap_dsMap :
    zeroMap ≠ dsMap ∧ CommDGAlgebra.IsHomotopic circle.toCommDGAlgebra interval zeroMap dsMap :=
  ⟨zeroMap_ne_dsMap, ⟨intervalHomotopy⟩⟩

end RT.Witnesses.AlgebraicTopology.RationalHomotopy.WeightGrading
