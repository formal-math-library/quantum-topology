/-
The shrinking criterion for maps of compact metric spaces: statement.
-/
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The shrinking criterion

* `TopologicalFour.Decomposition.tendstoUniformly_homeomorph_iff_shrinkable`: a surjection of
  compact metric spaces is a uniform limit of homeomorphisms exactly when its point preimages can
  be shrunk by homeomorphisms of the domain that move their images little.
-/

open Filter

namespace TopologicalFour.Decomposition

universe u v

/-- **The shrinking criterion of Bing.**  Let `f` be a continuous map of a compact metric space
`X` onto a compact metric space `Y`.  Some sequence of homeomorphisms `X ≃ Y` tends to `f`
uniformly if and only if for each `ε > 0` a self-homeomorphism `h` of `X` has
`dist (f (h x)) (f x) < ε` at every point and sends each point preimage of `f` to a set of
diameter less than `ε`.

Catalogue: qt-thm-w-step-shrinking-criterion
See more: Behrens, Kalmár, Kim, Powell, Ray (editors), The disc embedding theorem, shrinking criterion
Convention: within `ε` is measured by the supremum distance, strictly; compact metric spaces may be empty. -/
theorem tendstoUniformly_homeomorph_iff_shrinkable
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {f : X → Y} (hf : Continuous f) (hsurj : Function.Surjective f) :
    (∃ φ : ℕ → X ≃ₜ Y, TendstoUniformly (fun n => ⇑(φ n)) f atTop) ↔
      ∀ ε > (0 : ℝ), ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
        ∀ y, Metric.diam (h '' (f ⁻¹' {y})) < ε :=
  sorry

end TopologicalFour.Decomposition
