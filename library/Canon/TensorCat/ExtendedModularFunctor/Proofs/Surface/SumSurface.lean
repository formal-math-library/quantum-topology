/-
Maps into the disjoint union of two extended surfaces.
-/
import Canon.Lemmas.Bordism.SumSurface

/-!
# Maps into the disjoint union of two extended surfaces

## Main results

* `BordismPresentation.ModularFunctor.preservesOrientationAt_of_inl`, `..._of_inr`: maps into one
  summand.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Metric Set Function AlgebraicTopology Filter

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {φ : ℂ → (S.surface.sum T.surface).carrier} {z : ℂ}

/-- A map which lies in the first summand near a point preserves orientation as a map into it. -/
theorem preservesOrientationAt_of_inl (hc : ContinuousAt φ z)
    (h : Surface.PreservesOrientationAt (S.surface.sum T.surface).orientation φ z)
    {x : S.surface.carrier} (hx : φ z = Sum.inl x) :
    ∃ ψ : ℂ → S.surface.carrier, φ =ᶠ[𝓝 z] Sum.inl ∘ ψ ∧ ContinuousAt ψ z ∧
      Surface.PreservesOrientationAt S.surface.orientation ψ z := by
  let ψ : ℂ → S.surface.carrier := fun w => Sum.elim id (fun _ => x) (φ w)
  have hψ : φ =ᶠ[𝓝 z] Sum.inl ∘ ψ := by
    filter_upwards [hc.preimage_mem_nhds (isOpen_range_inl.mem_nhds
      (by rw [hx]; exact mem_range_self x))] with w ⟨q, hq⟩
    show φ w = Sum.inl (Sum.elim id (fun _ => x) (φ w))
    rw [← hq]
    rfl
  obtain ⟨A, hA, hd⟩ := h.congr hψ
  exact ⟨ψ, hψ, (continuous_id.sumElim continuous_const).continuousAt.comp hc,
    A, hA, hd.congr (Eventually.of_forall fun w => congrArg _ extChartAt_inl_apply)⟩

/-- A map which lies in the second summand near a point preserves orientation as a map into it. -/
theorem preservesOrientationAt_of_inr (hc : ContinuousAt φ z)
    (h : Surface.PreservesOrientationAt (S.surface.sum T.surface).orientation φ z)
    {y : T.surface.carrier} (hy : φ z = Sum.inr y) :
    ∃ ψ : ℂ → T.surface.carrier, φ =ᶠ[𝓝 z] Sum.inr ∘ ψ ∧ ContinuousAt ψ z ∧
      Surface.PreservesOrientationAt T.surface.orientation ψ z := by
  let ψ : ℂ → T.surface.carrier := fun w => Sum.elim (fun _ => y) id (φ w)
  have hψ : φ =ᶠ[𝓝 z] Sum.inr ∘ ψ := by
    filter_upwards [hc.preimage_mem_nhds (isOpen_range_inr.mem_nhds
      (by rw [hy]; exact mem_range_self y))] with w ⟨q, hq⟩
    show φ w = Sum.inr (Sum.elim (fun _ => y) id (φ w))
    rw [← hq]
    rfl
  obtain ⟨A, hA, hd⟩ := h.congr hψ
  exact ⟨ψ, hψ, (continuous_const.sumElim continuous_id).continuousAt.comp hc,
    A, hA, hd.congr (Eventually.of_forall fun w => congrArg _ extChartAt_inr_apply)⟩

end BordismPresentation.ModularFunctor

end
