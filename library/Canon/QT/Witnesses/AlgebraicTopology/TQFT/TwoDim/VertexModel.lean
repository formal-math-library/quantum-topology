import Canon.AlgebraicTopology.TQFT.TwoDim.VertexModel
import Canon.AlgebraicTopology.TQFT.TwoDim.VertexModel.Sanity

namespace QT.Witnesses.AlgebraicTopology.TQFT.TwoDim.VertexModel

/-- The two colours of `VertexModel.Sanity.w14` carry different weights `N_1 = 1 ≠ 4 = N_2`. -/
theorem w14_weights_ne : VertexModel.Sanity.w14.N 0 ≠ VertexModel.Sanity.w14.N 1 := by
  simp only [VertexModel.Sanity.w14]
  norm_num

end QT.Witnesses.AlgebraicTopology.TQFT.TwoDim.VertexModel

