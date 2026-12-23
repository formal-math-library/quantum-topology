/-
Oriented bicollars of the zero set of a function.
-/
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Manifold.Orientation.Prod
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Oriented bicollars of level surfaces

A hypersurface of an oriented manifold is often given as the zero set of a real function `h` that
changes its sign there.  An oriented bicollar of it is a product neighbourhood `F × ℝ` in which
`h` has the sign of the second coordinate.  It shows that the zero set is a two-sided hypersurface,
and orients it.

## Main definition

* `Published2.LevelSurface.IsOrientedBicollar oF oM h c`: the map `c : F × ℝ → M` is an oriented
  bicollar of the zero set of `h : M → ℝ`.
-/

open Function Set
open scoped ContDiff Manifold

namespace Published2.LevelSurface

variable {EF HF EM HM : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  [TopologicalSpace HF] {J : ModelWithCorners ℝ EF HF}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold J 1 F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I 1 M]

/-- The map `c : F × ℝ → M` is an **oriented bicollar of the zero set** of the function `h` on the
oriented manifold `M`: it is an orientation-preserving diffeomorphism of `F × ℝ` onto an open
subset of `M` that contains all zeros of `h`, and the value of `h` at `c (x, t)` has the sign
of `t`.

So the zero set of `h` is a copy `c (F × {0})` of `F`, with `h < 0` on one side of it and `h > 0`
on the other.  In a 3-manifold `M` it is a surface, and a closed one exactly when `F` is.

See more: standard textbooks
Convention: `F × ℝ` has the product orientation, `F` first and the line, oriented by the vector `1`, second. -/
def IsOrientedBicollar (oF : Manifold.Orientation J F) (oM : Manifold.Orientation I M) (h : M → ℝ)
    (c : F × ℝ → M) : Prop :=
  IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ c ∧ Injective c ∧
    (oF.prod Manifold.lineOrientation).Preserves oM c ∧
    (∀ x t, SignType.sign (h (c (x, t))) = SignType.sign t) ∧ h ⁻¹' {0} ⊆ range c

end Published2.LevelSurface
