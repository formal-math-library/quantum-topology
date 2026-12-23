/-
The shrinking criterion of Bing: statement.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Bing's shrinking criterion

A continuous surjection between compact metric spaces is approximable by homeomorphisms exactly
when its point preimages can be shrunk by homeomorphisms of the source that hardly move the map.

## Main statements

* `ShrinkingCriterion.exists_tendstoUniformly_homeomorph_iff`: the criterion.
-/

open Filter Metric

namespace ShrinkingCriterion

/-- **Bing's shrinking criterion.**  Let `f : X → Y` be a continuous surjection of compact metric
spaces.  There is a sequence of homeomorphisms `X ≃ₜ Y` converging uniformly to `f` if and only if
for every `ε > 0` some homeomorphism `h` of `X` satisfies `dist (f (h x)) (f x) < ε` for all `x`
and carries every fibre `f ⁻¹' {y}` to a set of diameter less than `ε`.

Catalogue: qt-thm-w-step-shrinking-criterion -/
theorem exists_tendstoUniformly_homeomorph_iff {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] (f : X → Y) (hf : Continuous f)
    (hs : Function.Surjective f) :
    (∃ g : ℕ → X ≃ₜ Y, TendstoUniformly (fun n => ⇑(g n)) f atTop) ↔
      ∀ ε > 0, ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
        ∀ y, diam (h '' (f ⁻¹' {y})) < ε :=
  sorry

end ShrinkingCriterion
