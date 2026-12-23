import Canon.Lemmas.TangleGeneral.LineProjection
import Canon.Lemmas.TangleGeneral.SmoothGraph
import Canon.Lemmas.TangleGeneral.UnitTime
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Slope

/-!
# Forward connected curves

A connected member of a family of curves on which one horizontal covector vanishes on no velocity
is one smooth curve by horizontal length, counted from any of its points in the sense in which
the covector increases.

## Main results

* `TangleGeneral.Generation.exists_forwardCurve`: the curve.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {P : Type} [TopologicalSpace P] {S : Set ((Fin (k + 1) → ℝ) × P)}

/-- A covector on the horizontal part as a continuous linear form. -/
private def forwardForm (ξ : Fin k → ℝ) : (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ i, ξ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) i.castSucc

/-- Its values. -/
private theorem forwardForm_apply (ξ : Fin k → ℝ) (u : Fin (k + 1) → ℝ) :
    forwardForm ξ u = ξ ⬝ᵥ horizontalCoords u := by
  simp [forwardForm, dotProduct, horizontalCoords]

/-- Near each of its points the member is a smooth section over values of the covector. -/
private theorem exists_localSection (hS : IsFibrewiseSubmanifold 1 S) {s : P} {ξ : Fin k → ℝ}
    (hfor : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → deriv c 0 ≠ 0 →
      (∀ᶠ t in 𝓝 0, (c t, s) ∈ S) → ξ ⬝ᵥ horizontalCoords (deriv c 0) ≠ 0)
    {y : Fin (k + 1) → ℝ} (hy : (y, s) ∈ S) :
    ∃ W ∈ 𝓝 y, ∃ (J : Set ℝ) (τ : ℝ → Fin (k + 1) → ℝ), IsOpen J ∧
      J.OrdConnected ∧ ContDiffOn ℝ ∞ τ J ∧ (∀ r ∈ J, (τ r, s) ∈ S ∧ forwardForm ξ (τ r) = r) ∧
      ∀ z ∈ {z | (z, s) ∈ S} ∩ W, forwardForm ξ z ∈ J ∧ τ (forwardForm ξ z) = z := by
  set f := forwardForm ξ with hf
  obtain ⟨O, W, g, τc, hO, hW, hpW, hg, hτc, hgS, hback, -⟩ :=
    exists_lineChart hS (p₀ := (y, s)) hy
  obtain ⟨ha, hgy⟩ := hback _ hpW hy
  set U : Set ℝ := {a | (a, s) ∈ O}
  have hU : IsOpen U := hO.preimage (by fun_prop)
  set G : ℝ → Fin (k + 1) → ℝ := fun a ↦ g (a, s)
  have hG : ContDiffOn ℝ ∞ G U := fun a ha ↦ (hg.1 (a, s) ha).contDiffWithinAt
  have hne : deriv (f ∘ G) (τc y) ≠ 0 := by
    have hd : HasDerivAt G (fibreDeriv g (τc y, s) 1) (τc y) :=
      (hg.hasFDerivAt ha).hasDerivAt
    have hadd : ContDiff ℝ ∞ fun t : ℝ ↦ τc y + t := contDiff_const.add contDiff_id
    have h := hfor (fun t ↦ G (τc y + t))
      (ContDiffAt.comp (g := G) (0 : ℝ) (by rw [add_zero]; exact hG.contDiffAt (hU.mem_nhds ha))
        hadd.contDiffAt)
      (by rw [deriv_comp_const_add G, add_zero, hd.deriv]; exact (hgS _ ha).2)
      ((hadd.continuous.continuousAt.eventually
        (hU.mem_nhds (show τc y + 0 ∈ U by rw [add_zero]; exact ha))).mono
          fun t ht ↦ (hgS _ ht).1)
    rw [deriv_comp_const_add G, add_zero, hd.deriv, ← forwardForm_apply] at h
    rwa [(f.hasFDerivAt.comp_hasDerivAt _ hd).deriv]
  obtain ⟨V, W', inv, hV, haV, hVU, hW', hFa, hinv, hVW, hW'V⟩ :=
    exists_smoothLocalInverse hU (f.contDiff.comp_contDiffOn hG) (x := τc y) ha (by
      rw [← toSpanSingleton_deriv]
      exact ⟨fun a b e ↦ mul_right_cancel₀ hne (by simpa using e),
        fun b ↦ ⟨b / deriv (f ∘ G) (τc y), by simp [hne]⟩⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hW'.mem_nhds hFa)
  refine ⟨{z | (z, s) ∈ W} ∩ τc ⁻¹' V ∩ f ⁻¹' Metric.ball ((f ∘ G) (τc y)) δ, ?_,
    Metric.ball ((f ∘ G) (τc y)) δ, G ∘ inv, Metric.isOpen_ball,
    (convex_ball _ _).ordConnected,
    hG.comp (hinv.mono hball) fun r hr ↦ hVU (hW'V r (hball hr)).1,
    fun r hr ↦ ⟨(hgS _ (hVU (hW'V r (hball hr)).1)).1, (hW'V r (hball hr)).2⟩, ?_⟩
  · refine inter_mem (inter_mem ((hW.preimage (by fun_prop)).mem_nhds hpW)
      (hτc.continuousAt.preimage_mem_nhds (hV.mem_nhds haV))) ?_
    refine f.continuous.continuousAt.preimage_mem_nhds ?_
    rw [show f y = (f ∘ G) (τc y) from (congrArg f hgy).symm]
    exact Metric.ball_mem_nhds _ hδ
  · rintro z ⟨hz, ⟨hzW, hzV⟩, hzJ⟩
    refine ⟨hzJ, ?_⟩
    have hzG : G (τc z) = z := (hback (z, s) hzW hz).2
    calc G (inv (f z)) = G (inv ((f ∘ G) (τc z))) := by rw [Function.comp_apply, hzG]
      _ = z := by rw [(hVW _ hzV).2, hzG]

/-- **Forward connected curves** are smooth curves by horizontal length. -/
theorem exists_forwardCurve (hS : IsFibrewiseSubmanifold 1 S) {s : P}
    (hA : IsPreconnected {y | (y, s) ∈ S}) {y₀ : Fin (k + 1) → ℝ} (hy₀ : (y₀, s) ∈ S)
    {ξ : Fin k → ℝ} (hfor : ∀ c : ℝ → Fin (k + 1) → ℝ, ContDiffAt ℝ ∞ c 0 → deriv c 0 ≠ 0 →
      (∀ᶠ t in 𝓝 0, (c t, s) ∈ S) → ξ ⬝ᵥ horizontalCoords (deriv c 0) ≠ 0) :
    ∃ (D : Set ℝ) (γ : ℝ → Fin (k + 1) → ℝ), IsOpen D ∧ D.OrdConnected ∧ (0 : ℝ) ∈ D ∧
      γ 0 = y₀ ∧ ContDiffOn ℝ ∞ γ D ∧ γ '' D = {y | (y, s) ∈ S} ∧ InjOn γ D ∧
      (∀ C ⊆ {y | (y, s) ∈ S}, IsCompact C → IsCompact (D ∩ γ ⁻¹' C)) ∧
      ∀ v ∈ D, horizontalCoords (deriv γ v) ⬝ᵥ horizontalCoords (deriv γ v) = 1 ∧
        0 < ξ ⬝ᵥ horizontalCoords (deriv γ v) := by
  set A : Set (Fin (k + 1) → ℝ) := {y | (y, s) ∈ S}
  set f := forwardForm ξ with hf
  have hloc := fun y (hy : y ∈ A) ↦ exists_localSection (ξ := ξ) hS hfor (y := y) hy
  have hinj : InjOn f A := injOn_of_localSection hA fun y hy ↦
    let ⟨W, hW, J, τ, _, hJ, hτ, h⟩ := hloc y hy
    ⟨W, hW, J, τ, hJ, hτ.continuousOn, h⟩
  set I := f '' A
  set σ := Function.invFunOn f A
  have hσ : ∀ r ∈ I, σ r ∈ A ∧ f (σ r) = r := fun r hr ↦
    ⟨Function.invFunOn_mem hr, Function.invFunOn_eq hr⟩
  have hnear : ∀ r ∈ I, ∃ J, IsOpen J ∧ r ∈ J ∧ J ⊆ I ∧ ContDiffOn ℝ ∞ σ J := fun r hr ↦ by
    obtain ⟨W, hW, J, τ, hJo, -, hτ, hτA, huniq⟩ := hloc _ (hσ r hr).1
    refine ⟨J, hJo, (hσ r hr).2 ▸ (huniq _ ⟨(hσ r hr).1, mem_of_mem_nhds hW⟩).1,
      fun q hq ↦ ⟨τ q, hτA q hq⟩, hτ.congr fun q hq ↦ ?_⟩
    exact hinj (hσ q ⟨τ q, hτA q hq⟩).1 (hτA q hq).1
      ((hσ q ⟨τ q, hτA q hq⟩).2.trans (hτA q hq).2.symm)
  have hI : IsOpen I := isOpen_iff_mem_nhds.2 fun r hr ↦
    let ⟨J, hJ, hrJ, hJI, _⟩ := hnear r hr
    mem_of_superset (hJ.mem_nhds hrJ) hJI
  have hσc : ContDiffOn ℝ ∞ σ I := fun r hr ↦
    let ⟨J, hJ, hrJ, _, h⟩ := hnear r hr
    (h.contDiffAt (hJ.mem_nhds hrJ)).contDiffWithinAt
  have hd : ∀ r ∈ I, HasDerivAt σ (deriv σ r) r := fun r hr ↦
    ((hσc.contDiffAt (hI.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hξ : ∀ r ∈ I, ξ ⬝ᵥ horizontalCoords (deriv σ r) = 1 := fun r hr ↦ by
    rw [← forwardForm_apply]
    exact ((f.hasFDerivAt.comp_hasDerivAt r (hd r hr)).congr_of_eventuallyEq
      (eventually_of_mem (hI.mem_nhds hr) fun q hq ↦ (hσ q hq).2.symm)).unique (hasDerivAt_id r)
  set ρ := fun r ↦ √(horizontalCoords (deriv σ r) ⬝ᵥ horizontalCoords (deriv σ r))
  have hsq : ∀ r ∈ I, 0 < horizontalCoords (deriv σ r) ⬝ᵥ horizontalCoords (deriv σ r) := fun r hr ↦
    horizontalCoords_sq_pos fun h ↦ by simpa [h] using hξ r hr
  have hσ' : ContDiffOn ℝ ∞ (deriv σ) I := hσc.deriv_of_isOpen hI le_rfl
  have hρ : ContDiffOn ℝ ∞ ρ I := ((by
      unfold horizontalCoords dotProduct
      fun_prop : ContDiff ℝ ∞ fun u : Fin (k + 1) → ℝ ↦ horizontalCoords u ⬝ᵥ horizontalCoords u)
    |>.comp_contDiffOn hσ').sqrt fun r hr ↦ (hsq r hr).ne'
  have hr₀ : f y₀ ∈ I := mem_image_of_mem f hy₀
  have hIc : I.OrdConnected := (hA.image f f.continuous.continuousOn).ordConnected
  obtain ⟨D, θ, hD, hDc, h0D, hθ₀, hθ, himg, hmono, hθd, hV⟩ :=
    exists_unitTime hI hIc hρ (fun r hr ↦ Real.sqrt_pos.2 (hsq r hr)) hr₀
  have hθI : ∀ v ∈ D, θ v ∈ I := fun v hv ↦ himg ▸ mem_image_of_mem θ hv
  refine ⟨D, σ ∘ θ, hD, hDc, h0D, ?_, hσc.comp hθ hθI, ?_, ?_, fun C hCA hC ↦ ?_,
    fun v hv ↦ ?_⟩
  · rw [Function.comp_apply, hθ₀]
    exact hinj (hσ _ hr₀).1 hy₀ (hσ _ hr₀).2
  · rw [image_comp, himg]
    refine Subset.antisymm (image_subset_iff.2 fun r hr ↦ (hσ r hr).1) fun y hy ↦
      ⟨f y, mem_image_of_mem f hy, hinj (hσ _ ?_).1 hy (hσ _ ?_).2⟩ <;>
    exact mem_image_of_mem f hy
  · intro a ha b hb e
    refine hmono.injOn ha hb ?_
    rw [← (hσ _ (hθI a ha)).2, ← (hσ _ (hθI b hb)).2]
    exact congrArg f e
  · suffices e : D ∩ (σ ∘ θ) ⁻¹' C = (fun r ↦ ∫ t in f y₀..r, ρ t) '' (f '' C) by
      rw [e]
      exact (hC.image f.continuous).image_of_continuousOn fun r hr ↦
        (hasDerivAt_integral_of_ordConnected hI hIc hρ.continuousOn hr₀
          (image_mono hCA hr)).continuousAt.continuousWithinAt
    refine Subset.antisymm (fun v hv ↦ ⟨θ v, ⟨_, hv.2, (hσ _ (hθI v hv.1)).2⟩, ?_⟩) ?_
    · exact hmono.injOn (hV _ (hθI v hv.1)).1 hv.1 (hV _ (hθI v hv.1)).2
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨hD', hθ'⟩ := hV _ (mem_image_of_mem f (hCA hy))
      refine ⟨hD', ?_⟩
      rw [mem_preimage, Function.comp_apply, hθ',
        hinj (hσ _ (mem_image_of_mem f (hCA hy))).1 (hCA hy) (hσ _ (mem_image_of_mem f (hCA hy))).2]
      exact hy
  · rw [((hd _ (hθI v hv)).scomp v (hθd v hv)).deriv]
    rw [show horizontalCoords ((ρ (θ v))⁻¹ • deriv σ (θ v)) =
      (ρ (θ v))⁻¹ • horizontalCoords (deriv σ (θ v)) from rfl]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hξ _ (hθI v hv), mul_one]
    refine ⟨?_, inv_pos.2 (Real.sqrt_pos.2 (hsq _ (hθI v hv)))⟩
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hsq _ (hθI v hv)).le,
      inv_mul_cancel₀ (hsq _ (hθI v hv)).ne']

end TangleGeneral.Generation
