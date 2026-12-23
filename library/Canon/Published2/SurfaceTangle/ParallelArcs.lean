/-
Tangles of the bigon that consist of parallel arcs.
-/
import Canon.Published2.SurfaceTangle.VerticalFraming
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Parallel arcs

The bigon has two boundary edges, and the simplest of its tangles run straight from one edge to the
other, without turning back and without crossing.  The bigon is modelled by the strip `[0, 1] × ℝ`,
whose edges are the lines over `0` and `1`.

## Main definition

* `Published2.SurfaceTangle.IsParallelArcs T`: the tangle `T` of the bigon consists of parallel
  arcs.
-/

open scoped Manifold ContDiff

open Set

namespace Published2.SurfaceTangle

/-- Parallel arcs `t ↦ ((t, j), j)` in the thickened strip, one for each `j < n`: the arc with the
number `j` runs across the strip on the line of the points `(t, j)`, at the height `j`. -/
noncomputable def straightArcs (n : ℕ) (j : Fin n) (t : ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  ((projIcc 0 1 zero_le_one t, j), j)

/-- The tangle `T` of the bigon consists of *parallel arcs*.  Up to isotopy, it is formed by
finitely many vertically framed arcs that run straight across the bigon, each from the left edge to
the right edge, one beside the other and at different heights.  The labels of the ends are
arbitrary.

See more: costantino-le-stated-skein p.19
See more: bonahon-wong-quantum-traces p.18
Convention: the bigon is the strip `[0, 1] × ℝ`; the heights of the ends are in the same order on both edges, and there may be no arc at all. -/
def IsParallelArcs {L : Type*}
    (T : SurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) L) : Prop :=
  ∃ (n : ℕ) (h : IsPresentation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (verticalFraming (fun i : Fin 0 => i.elim0) (1 / 4))
      (verticalFraming (straightArcs n) (1 / 4)))
    (σ : Fin n → Bool → L), IsIsotopic T (ofCurves h σ)

end Published2.SurfaceTangle
