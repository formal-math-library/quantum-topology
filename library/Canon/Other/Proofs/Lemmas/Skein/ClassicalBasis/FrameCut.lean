import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CrossingFrame
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CutLayout
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Slide

/-!
# Cuts of moving curves at a crossing frame

For a crossing frame at all times, a cut is a layout of outer and middle parameter intervals at
each time: the middle intervals are the parts of the strands over the axis segments
`[-19/20, 19/20]`, the bases stay, the order stays, and each outer interval is carried to its
place at another time by an increasing slide of its place at time zero.

## Main definitions

* `Canon.MarkedSurface.coreWidth`, `Canon.MarkedSurface.FrameCut`.
-/

noncomputable section

namespace Canon.MarkedSurface

/-- Half the parameter length of the part of a strand over an axis segment `[-19/20, 19/20]`. -/
def coreWidth (ρ : ℝ) : ℝ := ρ * Real.arctan (19 / 20)

/-- Layouts at all times for moving centres `a`, with bases, order and slides fit for each time. -/
structure FrameCut {n : ℕ} (isArc : Fin n → Bool) (k : Fin 2 → Fin n) (a : Fin 2 → ℝ → ℝ)
    (ρ : ℝ) where
  /-- The layout at each time. -/
  layout : ℝ → CutLayout isArc k
  radius_eq : ∀ s, (layout s).radius = coreWidth ρ
  centre_eq : ∀ s m, (layout s).centre m = a m s
  base_eq : ∀ s, (layout s).base = (layout 0).base
  mark_eq : ∀ s, (layout s).mark = (layout 0).mark
  deriv_slide_pos : ∀ s o t, 0 < deriv (Canon.slide ((layout 0).start o) ((layout 0).stop o)
    ((layout s).start o) ((layout s).stop o)) t

end Canon.MarkedSurface

end
