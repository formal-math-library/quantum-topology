import Canon.Skein.CharacterVariety.Casson

open scoped Manifold

namespace OrientProbe

/-- The orientations of the closed half-space `ℍ³ = EuclideanHalfSpace 3`, a manifold with
boundary over the model `𝓡∂ 3`, in the sense of `ManifoldOrientation`. -/
abbrev HalfSpaceOrientation : Type :=
  ManifoldOrientation (𝓡∂ 3) (EuclideanHalfSpace 3)

end OrientProbe
