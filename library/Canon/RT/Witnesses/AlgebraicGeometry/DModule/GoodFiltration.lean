import Canon.AlgebraicGeometry.DModule.GoodFiltration
import Canon.AlgebraicGeometry.DModule.GoodFiltration.Sanity

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.DModule.GoodFiltration

open MvPolynomial

/-- Rank two: `E = y₁ ∂₁ + y₂ ∂₂` satisfies `E(y_i) = y_i`. -/
theorem transversalChartRankTwo_eulerField_X (i : Fin 2) :
    (Algebra.transversalChartRankTwo.eulerField 1 : Module.End ℚ (MvPolynomial (Fin 2) ℚ)) (X i) =
      X i :=
  Algebra.transversalChart_eulerField_X ℚ (Fin 2) i

end RT.Witnesses.AlgebraicGeometry.DModule.GoodFiltration
