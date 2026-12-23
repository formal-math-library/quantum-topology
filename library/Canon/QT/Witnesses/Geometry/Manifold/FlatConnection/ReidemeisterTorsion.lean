import Canon.Geometry.Manifold.FlatConnection.ReidemeisterTorsion
import Canon.Geometry.Manifold.FlatConnection.ReidemeisterTorsion.Sanity

open scoped Manifold

namespace QT.Witnesses.Geometry.Manifold.FlatConnection.ReidemeisterTorsion

/-- `TorsionModel` is inhabited at `ℝˣ`, `A = 0`, `M = S¹`. -/
theorem nonempty_circleTrivialModel :
    Nonempty (LieGroup.TorsionModel 𝓘(ℝ, ℝ) (𝓡 1) TrivialCircle.A0) :=
  ⟨TrivialCircle.circleTrivialModel⟩

end QT.Witnesses.Geometry.Manifold.FlatConnection.ReidemeisterTorsion
