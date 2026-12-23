import Canon.Lemmas.Topology.ShrinkingCriterion
import Canon.Topology.MetricSpace.ShrinkingCriterion.Statements

/-!
# Bing's shrinking criterion: proof
-/

open Filter Metric

namespace ShrinkingCriterion

/-- Bing's shrinking criterion.

Route: the category argument for the shrinking criterion. One direction composes two close
homeomorphisms (`exists_shrink`). In the other the maps in the closure of the composites `f ∘ h`
with small point preimages are open (`isOpen_small_fibers`) and dense, so Baire's theorem
(`dense_iInter_of_isOpen`) gives an injective one near `f`, surjective by `isClosed_surjective`
(`exists_homeomorph_near_eqOn`, with empty fixed set). -/
theorem exists_tendstoUniformly_homeomorph_iff_proved {X Y : Type*} [MetricSpace X]
    [CompactSpace X] [MetricSpace Y] [CompactSpace Y] (f : X → Y) (hf : Continuous f)
    (hs : Function.Surjective f) :
    (∃ g : ℕ → X ≃ₜ Y, TendstoUniformly (fun n => ⇑(g n)) f atTop) ↔
      ∀ ε > 0, ∃ h : X ≃ₜ X, (∀ x, dist (f (h x)) (f x) < ε) ∧
        ∀ y, diam (h '' (f ⁻¹' {y})) < ε :=
  exists_tendstoUniformly_iff_shrink hf hs

end ShrinkingCriterion
