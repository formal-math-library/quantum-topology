/-
The core curve of an annular band as a loop.
-/
import Canon.Published2.DehnTwist.Band

/-!
# The core loop of an annular band

The core of an annular band is a closed curve.  Read as a loop it starts at the centre of the band,
the point of the core with the parameter `1`, so that it has a class in the fundamental group of the
surface at this point.

## Main definition

* `Published2.DehnTwist.AnnularBand.coreLoop`: the core of a band as a loop at its centre.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.DehnTwist.AnnularBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The *core loop* of an annular band `b`: the core curve of the band as a loop based at the centre
`b(1, 1/2)` of the band, which runs once around the band, `t ↦ b(exp (2πi t), 1/2)`.

See more: standard textbooks
Convention: the loop has the direction in which the parametrisation of the band runs along the circle. -/
def coreLoop (b : AnnularBand I S) : Path (b.core 1) (b.core 1) where
  toFun t := b.core (Circle.exp (2 * Real.pi * t))
  continuous_toFun := by
    have := b.isEmbedding.continuous
    unfold core
    fun_prop
  source' := by simp
  target' := by simp

end Published2.DehnTwist.AnnularBand
