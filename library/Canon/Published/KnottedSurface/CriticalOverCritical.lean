/-
The degeneration of a surface in 4-space with two critical points one over the other.
-/
import Canon.Geometry.Manifold.Jet.Transversality

/-!
# Two critical points one over the other

A surface in 4-space is seen as a movie: one coordinate is the time, and every frame is projected
along a direction of view. In a generic movie the critical points of the time, at which a circle is
born or dies or two strands join, come one at a time and not over each other. This file names the
degeneration in which two of them occur at the same time and at the same place of the frame, as a set
of pairs of jets.

## Main definitions

* `Published.KnottedSurface.criticalOverCritical I M π τ`: the pairs of jets of first order of maps
  from `M`, with time `τ` and projection `π`, that are critical for the time and lie one over the
  other.
-/

open Manifold
open scoped Manifold ContDiff

namespace Published.KnottedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **degeneration of two critical points one over the other**, for maps from a surface `M` to a
4-space `W` with a time coordinate `τ` and a projection `π` along the direction of view: the pairs of
jets of first order, at two different points of `M`, for which the time is critical at both points, the
two times are equal and the two points have the same projection. A smooth surface has the degeneration
at two of its points when the pair of its jets there lies in this set.

See more: schommer-pries-thesis-2d-extended-tqft p.38
Convention: the source has functions on any manifold, the case of the time alone (`π = 0`), for which two critical points have the same value; the projection is added for surfaces in 4-space, as in the movies of Carter, Rieger and Saito. Any manifold `M`, normed space `W` and projection `π` are allowed. -/
def criticalOverCritical (π : W →L[ℝ] V) (τ : W →L[ℝ] ℝ) :
    Set (MultijetSpace I 𝓘(ℝ, W) M W fun _ : Fin 2 => 1) :=
  {p | (∀ i, τ ∘L JetSpace.differential le_rfl (p.1 i) = 0) ∧
    τ (p.1 0).ends.2 = τ (p.1 1).ends.2 ∧ π (p.1 0).ends.2 = π (p.1 1).ends.2}

end Published.KnottedSurface
