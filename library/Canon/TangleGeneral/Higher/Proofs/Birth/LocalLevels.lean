import Canon.TangleGeneral.Higher.Proofs.Birth.Squeeze.Levels
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Level points of a locally smooth fold

Let the values along the fold of a star over an extended simplex be, near each point of the fold,
the restrictions of functions smooth at that point, with no condition away from the fold.  Then
the point at which the fold takes a smooth level is smooth, by the implicit function theorem and
the uniqueness of that point.

## Main results

* `TangleGeneral.Higher.isSmooth_of_contDiffAt`: smoothness is a property at each point.
* `TangleGeneral.Higher.isSmooth_levelPoint_of_local`: the level points are smooth.
-/

open Set Filter HigherBord
open CobordismLow
open CobordismLow.Sites (IsStarFold IsLevel levelPoint)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val continuous_simplexPoint
  contDiff_simplexPoint_val)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {l : ℕ}

/-- A map which at each point is near it the restriction of one smooth at that point is smooth. -/
theorem isSmooth_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ExtSimplex l → F}
    (h : ∀ s₀ : ExtSimplex l, ∃ G : (Fin (l + 1) → ℝ) → F,
      ContDiffAt ℝ ∞ G s₀.1 ∧ ∀ᶠ s in 𝓝 s₀, G s.1 = u s) :
    ExtSimplex.IsSmooth u := by
  refine ⟨fun w ↦ u (simplexPoint w), contDiff_iff_contDiffAt.2 fun w ↦ ?_,
    fun s ↦ congrArg u (simplexPoint_val s)⟩
  obtain ⟨G, hG, he⟩ := h (simplexPoint w)
  exact (hG.comp w contDiff_simplexPoint_val.contDiffAt).congr_of_eventuallyEq
    ((continuous_simplexPoint.continuousAt.eventually he).mono fun _ e ↦ e.symm)

variable {k : Fin 2 → ℕ} {D : MovingGrid (ExtSimplex l) k}

/-- **The points at smooth levels of a locally smooth fold are smooth.** -/
theorem isSmooth_levelPoint_of_local {μ : ℝ × ExtSimplex l → ℝ}
    {J : Set (ℝ × ExtSimplex l)} (h : IsStarFold D μ fun s ↦ {X | (X, s) ∈ J})
    (hloc : ∀ z ∈ J, ∃ g : ℝ × (Fin (l + 1) → ℝ) → ℝ,
      ContDiffAt ℝ ∞ g (z.1, z.2.1) ∧ (fun w ↦ g (w.1, w.2.1)) =ᶠ[𝓝 z] μ)
    {v : ExtSimplex l → ℝ} (hv : IsLevel D v) (hsm : ExtSimplex.IsSmooth v) :
    ExtSimplex.IsSmooth (levelPoint μ (fun s ↦ {X | (X, s) ∈ J}) v) := by
  obtain ⟨V, hV, hVv⟩ := hsm
  refine isSmooth_of_contDiffAt fun s₀ ↦ ?_
  obtain ⟨hmem, hval⟩ := h.levelPoint_spec hv s₀
  obtain ⟨j, hj⟩ := hv s₀
  set X₀ := levelPoint μ (fun s ↦ {X | (X, s) ∈ J}) v s₀
  obtain ⟨g, hg, hgμ⟩ := hloc (X₀, s₀) hmem
  let f : (Fin (l + 1) → ℝ) × ℝ → ℝ := fun z ↦ g (z.2, z.1) - V z.1
  have hf : ContDiffAt ℝ ∞ f (s₀.1, X₀) :=
    (hg.comp (s₀.1, X₀) (contDiff_snd.prodMk contDiff_fst).contDiffAt).sub
      (hV.comp contDiff_fst).contDiffAt
  have hf₀ : f (s₀.1, X₀) = 0 := by
    simp [f, show g (X₀, s₀.1) = μ (X₀, s₀) from hgμ.self_of_nhds, hval, hVv]
  set d := fderiv ℝ f (s₀.1, X₀) (0, 1)
  have hd : 0 < d := by
    have hline : HasDerivAt (fun X : ℝ ↦ (s₀.1, X)) (0, 1) X₀ :=
      (hasDerivAt_const X₀ s₀.1).prodMk (hasDerivAt_id X₀)
    have e : (fun X : ℝ ↦ f (s₀.1, X) + v s₀) =ᶠ[𝓝 X₀] fun X ↦ μ (X, s₀) :=
      ((Continuous.prodMk_left s₀).continuousAt.eventually hgμ).mono fun X hX ↦ by
        simp [f, hVv, ← hX]
    show 0 < fderiv ℝ f (s₀.1, X₀) (0, 1)
    rw [← (((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt X₀ hline).add_const
      (v s₀)).deriv]
    show 0 < deriv (fun X : ℝ ↦ f (s₀.1, X) + v s₀) X₀
    rw [e.deriv_eq]
    exact h.rise s₀ j _ hj _ hmem hval
  have hinv : (fderiv ℝ f (s₀.1, X₀) ∘L .inr ℝ (Fin (l + 1) → ℝ) ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d hd.ne'), by
      refine ContinuousLinearMap.ext_ring ?_
      simp [d]⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hψ₀ := hf.implicitFunction_apply_self hn hinv
  have hψ := hf.contDiffAt_implicitFunction hn hinv
  refine ⟨hf.implicitFunction hn hinv, hψ, ?_⟩
  have hto : Tendsto (fun s : ExtSimplex l ↦ (hf.implicitFunction hn hinv s.1, s)) (𝓝 s₀)
      (𝓝 (X₀, s₀)) := by
    have hc := hψ.continuousAt.tendsto.comp (continuous_subtype_val.tendsto s₀)
    rw [hψ₀] at hc
    exact hc.prodMk_nhds tendsto_id
  filter_upwards [(continuous_subtype_val.tendsto s₀).eventually
    (hf.eventually_apply_implicitFunction hn hinv), hto.eventually hgμ,
    hto.eventually (h.isOpen.mem_nhds hmem)] with s h₁ h₂ h₃
  refine h.eq_levelPoint hv h₃ ?_
  simp only [f, hf₀] at h₁
  rw [← h₂]
  linarith [hVv s]

end TangleGeneral.Higher
