import Canon.Other.Proofs.Skein.FramedLink
import Canon.Other.Proofs.Skein.Stack

/-!
# Vertically framed links

A framed link in a thickening `F × (0, 1)` is vertically framed when its framing points upwards
along the interval. Such a link is recovered from its projection to `F` and the heights.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]

/-- A framed link in `F × (0, 1)` is vertically framed when each framing vector is parallel to
the interval and points towards `1`.


-/
def IsVerticallyFramed (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : Prop :=
  ∀ i t, ∃ c > (0 : ℝ), (L.band i t).2 = ((0, c) : E × ℝ)

end Canon.FramedLink

end
