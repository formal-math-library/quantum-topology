/-
Transverse double points of the projection of a link or tangle to a surface.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs

/-!
# Transverse double points of a projection

A link or tangle in a three-manifold `M` is drawn on a surface `F` by a projection `p : M → F`.  The
crossings of the drawing are the points at which it passes twice, in two different directions.

## Main definition

* `Published2.LinkProjection.IsTransverseDoublePoint I J p K x`: the point `x` of the surface is a
  transverse double point of the projection of `K`.
-/

open scoped Manifold ContDiff Topology

namespace Published2.LinkProjection

variable {E H M E' H' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] [TopologicalSpace F] [ChartedSpace H' F]

/-- The point `x` of the surface `F` is a **transverse double point** of the projection `p : M → F`
of the link or tangle `K`: exactly two points of `K` lie over it, and the strands `γ` and `δ` of `K`
that pass through these two points at time zero are projected to curves whose velocities at `x` span
the tangent plane of `F`.

See more: le-triangular p.5
See more: standard textbooks
Convention: `K` is the set of points of the link or tangle, without framing; a strand is a smooth curve that stays in `K` for a short time before and after time zero. -/
def IsTransverseDoublePoint (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (p : M → F) (K : Set M) (x : F) : Prop :=
  ∃ γ δ : ℝ → M, γ 0 ≠ δ 0 ∧ K ∩ p ⁻¹' {x} = {γ 0, δ 0} ∧
    (∀ᶠ t in 𝓝 0, γ t ∈ K ∧ ContMDiffAt 𝓘(ℝ) I ∞ γ t) ∧
    (∀ᶠ t in 𝓝 0, δ t ∈ K ∧ ContMDiffAt 𝓘(ℝ) I ∞ δ t) ∧
    Submodule.span ℝ (Set.range (![mfderiv 𝓘(ℝ) J (p ∘ γ) 0 (1 : ℝ),
      mfderiv 𝓘(ℝ) J (p ∘ δ) 0 (1 : ℝ)] : Fin 2 → E')) = ⊤

end Published2.LinkProjection
