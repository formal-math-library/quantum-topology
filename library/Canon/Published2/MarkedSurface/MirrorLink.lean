/-
The mirror image of a link in a marked surface.
-/
import Canon.Skein.MulticurveLink

/-!
# The mirror image of a link in a marked surface

The links of a marked surface are reflected in the surface: what was above is then below. On the
skein algebra of the surface this gives the bar involution.

## Main definition

* `Published2.MarkedSurface.mirrorLink X`: the link `X` with all orders reversed.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The mirror image of a link `X` in a marked surface: the link with the same curves as `X` in
which the order of the strands is reversed at every crossing and at every marked point.

See more: muller-skein-cluster-marked-surfaces p.13 -/
def mirrorLink (X : Skein.MulticurveLink I M) : Skein.MulticurveLink I M where
  curves := X.curves
  transverse := X.transverse
  Over a b := X.Over b a
  mem_of_over a b h := (X.mem_of_over b a h).imp fun _ h => h.symm
  over_total p a ha b hb := X.over_total p b hb a ha
  over_trans a b c h h' := X.over_trans c b a h' h
  over_antisymm p hp a ha b hb h h' := X.over_antisymm p hp a ha b hb h' h

end Published2.MarkedSurface
