/-
The shrinking criterion for maps of compact metric spaces: proof.
-/
import Canon.Lemmas.TopologicalFour.Shrinking
import Canon.TopologicalFour.Decomposition.Shrinking.Statements

/-!
# Proof of the shrinking criterion

Two approximating homeomorphisms give a shrinking one; conversely Baire's category theorem in the
space of maps gives homeomorphisms near a shrinkable surjection.
-/

open Filter

namespace TopologicalFour.Decomposition

universe u v

/-- **The shrinking criterion of Bing**, proved.

Route: nearness to homeomorphisms for every `ε` is uniform convergence of a sequence
(`TopologicalFour.forall_exists_homeomorph_iff_exists_tendstoUniformly`); two near homeomorphisms
compose to a shrinking one (`TopologicalFour.exists_shrinking_of_forall_exists_homeomorph`); the
converse is the argument by Baire category in the closure of the maps `f ∘ h`
(`TopologicalFour.exists_homeomorph_of_forall_exists_shrinking`). -/
theorem tendstoUniformly_homeomorph_iff_shrinkable_proved
    {X : Type u} {Y : Type v} [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {f : X → Y} (hf : Continuous f) (hsurj : Function.Surjective f) :
    (∃ φ : ℕ → X ≃ₜ Y, TendstoUniformly (fun n => ⇑(φ n)) f atTop) ↔
      ∀ ε > (0 : ℝ), ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
        ∀ y, Metric.diam (h '' (f ⁻¹' {y})) < ε := by
  rw [← forall_exists_homeomorph_iff_exists_tendstoUniformly]
  exact ⟨fun h _ hε => exists_shrinking_of_forall_exists_homeomorph h hε,
    fun h _ hε => exists_homeomorph_of_forall_exists_shrinking hf hsurj h hε⟩

end TopologicalFour.Decomposition
