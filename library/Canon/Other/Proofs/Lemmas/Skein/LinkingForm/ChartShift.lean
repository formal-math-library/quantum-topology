import Canon.Other.Proofs.Lemmas.Knot.LinkingNumber
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.ModelTangency
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Lemmas.Topology.MatrixPath
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shifts along the vertical framing of a chart

Moving a point of a chart along the image of the vertical vector misses a set, for all small
shifts, if in the coordinates of the chart the vertical shift misses it by a margin proportional
to the shift. A positive chart keeps the Gauss integrals of loops.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.LinkingForm

open FrameParity

variable {o : ManifoldOrientation (𝓡 3) E3} {φ : E3 → E3}

/-- The image of a point of the chart moved along the image of the vertical vector. -/
def pushMap (φ : E3 → E3) (ε : ℝ) (q : E3) : E3 := φ q + ε • fderiv ℝ φ q vertical

lemma norm_vertical : ‖vertical‖ = 1 := by simp [vertical]

lemma continuous_pushMap (hφ : IsPositiveEmbedding o φ) :
    Continuous fun z : ℝ × E3 => pushMap φ z.1 z.2 :=
  ((contDiff_of_isPositiveEmbedding hφ).continuous.comp continuous_snd).add
    (continuous_fst.smul
      ((((contDiff_of_isPositiveEmbedding hφ).continuous_fderiv (by simp)).comp
        continuous_snd).clm_apply continuous_const))

/-- If the vertical shift misses `T` by a margin proportional to the shift, small shifts along the
chart miss the image of `T`. -/
lemma eventually_pushMap_ne (hφ : IsPositiveEmbedding o φ) {K T : Set E3} (hK : IsCompact K)
    (hT : IsCompact T) {η : ℝ} (hη : 0 < η)
    (hcone : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ K, ∀ p ∈ T, η * ε ≤ ‖p - q - ε • vertical‖) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ K, ∀ p ∈ T, pushMap φ ε q ≠ φ p := by
  have hs := contDiff_of_isPositiveEmbedding hφ
  rw [eventually_nhdsWithin_iff] at hcone ⊢
  have h : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ z ∈ K ×ˢ T, 0 < ε →
      η * ε ≤ ‖z.2 - z.1 - ε • vertical‖ → pushMap φ ε z.1 ≠ φ z.2 := by
    refine (hK.prod hT).eventually_forall_of_forall_eventually fun ⟨q₀, p₀⟩ _ => ?_
    rcases ne_or_eq q₀ p₀ with hne | rfl
    · have hc : Continuous fun w : ℝ × E3 × E3 => pushMap φ w.1 w.2.1 - φ w.2.2 :=
        ((continuous_pushMap hφ).comp (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))).sub
          (hs.continuous.comp (continuous_snd.comp continuous_snd))
      filter_upwards [(hc.continuousAt (x := (0, q₀, p₀))).eventually_ne (y := 0) (by
        simpa [pushMap, sub_eq_zero] using hφ.1.injective.ne hne)] with w hw _ _ e
      exact hw (sub_eq_zero.2 e)
    · obtain ⟨c, hc, hlow⟩ := (fderiv ℝ φ q₀).toLinearMap.exists_antilipschitzWith
        (LinearMap.ker_eq_bot.2 (injective_fderiv hφ q₀))
      have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
      set δ := min (1 / (2 * c : ℝ)) (η / (8 * c)) with hδd
      have hδ : 0 < δ := lt_min (by positivity) (by positivity)
      have hδ₁ : (c : ℝ) * δ ≤ 1 / 2 := by
        calc (c : ℝ) * δ ≤ c * (1 / (2 * c)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc'.le
          _ = 1 / 2 := by field_simp
      have hδ₂ : (c : ℝ) * δ ≤ η / 8 := by
        calc (c : ℝ) * δ ≤ c * (η / (8 * c)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hc'.le
          _ = η / 8 := by field_simp
      have hstrict := (hs.contDiffAt.hasStrictFDerivAt (x := q₀) (by simp)).isLittleO.def hδ
      have hnear : ∀ᶠ q in 𝓝 q₀, ‖(fderiv ℝ φ q - fderiv ℝ φ q₀) vertical‖ ≤ δ := by
        have hcc : Continuous fun q => ‖(fderiv ℝ φ q - fderiv ℝ φ q₀) vertical‖ :=
          (((hs.continuous_fderiv (by simp)).sub continuous_const).clm_apply
            continuous_const).norm
        filter_upwards [hcc.continuousAt.eventually (Iio_mem_nhds (by simpa using hδ))] with q hq
        exact le_of_lt hq
      have hswap : Tendsto (fun w : ℝ × E3 × E3 => (w.2.2, w.2.1)) (𝓝 (0, q₀, q₀))
          (𝓝 (q₀, q₀)) := by
        have : Continuous fun w : ℝ × E3 × E3 => (w.2.2, w.2.1) := by fun_prop
        exact this.tendsto' _ _ rfl
      have hfst : Tendsto (fun w : ℝ × E3 × E3 => w.2.1) (𝓝 (0, q₀, q₀)) (𝓝 q₀) := by
        have : Continuous fun w : ℝ × E3 × E3 => w.2.1 := by fun_prop
        exact this.tendsto' _ _ rfl
      filter_upwards [hswap.eventually hstrict, hfst.eventually hnear] with ⟨ε, q, p⟩ hd hv hε hle e
      simp only at hd hv hle e
      set w := p - q - ε • vertical with hw
      have hpq : ‖p - q‖ ≤ ‖w‖ + ε := by
        calc ‖p - q‖ = ‖w + ε • vertical‖ := by simp [hw]
          _ ≤ ‖w‖ + ‖ε • vertical‖ := norm_add_le _ _
          _ = ‖w‖ + ε := by rw [norm_smul, norm_vertical, mul_one, Real.norm_of_nonneg hε.le]
      have hDw : fderiv ℝ φ q₀ w = ε • (fderiv ℝ φ q - fderiv ℝ φ q₀) vertical -
          (φ p - φ q - fderiv ℝ φ q₀ (p - q)) := by
        rw [← e, pushMap, add_sub_cancel_left, hw, map_sub, map_smul,
          sub_apply, smul_sub]
        abel
      have hl : ‖w‖ ≤ c * ‖fderiv ℝ φ q₀ w‖ :=
        by simpa using hlow.le_mul_dist w 0
      have hD : ‖fderiv ℝ φ q₀ w‖ ≤ δ * (2 * ε + ‖w‖) := by
        rw [hDw]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        nlinarith [mul_le_mul_of_nonneg_left hv hε.le, mul_le_mul_of_nonneg_left hpq hδ.le]
      nlinarith [mul_le_mul_of_nonneg_left hD hc'.le, norm_nonneg w,
        mul_le_mul_of_nonneg_right hδ₁ (norm_nonneg w), mul_le_mul_of_nonneg_right hδ₂ hε.le]
  filter_upwards [h, hcone] with ε hε hc hpos q hq p hp
  exact hε (q, p) ⟨hq, hp⟩ hpos (hc hpos q hq p hp)

/-- Small shifts along the chart miss a closed set if near its preimage they do so. -/
lemma eventually_pushMap_notMem (hφ : IsPositiveEmbedding o φ) {K T O X : Set E3}
    (hK : IsCompact K) (hT : IsCompact T) (hO : IsOpen O) (hKO : K ⊆ O)
    (hXT : O ∩ φ ⁻¹' X ⊆ T) {η : ℝ} (hη : 0 < η)
    (hcone : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ K, ∀ p ∈ T, η * ε ≤ ‖p - q - ε • vertical‖) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ K, pushMap φ ε q ∉ X := by
  have hin : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ K, pushMap φ ε q ∈ φ '' O :=
    hK.eventually_forall_of_forall_eventually fun q hq =>
      ((continuous_pushMap hφ).continuousAt (x := (0, q))).eventually_mem
        ((hφ.1.isOpenMap _ hO).mem_nhds ⟨q, hKO hq, by simp [pushMap]⟩)
  filter_upwards [nhdsWithin_le_nhds hin, eventually_pushMap_ne hφ hK hT hη hcone]
    with ε h₁ h₂ q hq hX
  obtain ⟨p, hp, e⟩ := h₁ q hq
  exact h₂ q hq p (hXT ⟨hp, show φ p ∈ X by rwa [e]⟩) e.symm

/-- A vertical shift from above the graph of a Lipschitz function of the first coordinate misses
what lies below it by a margin proportional to the shift. -/
lemma exists_cone_of_graph {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) {K T : Set E3}
    (hf : ∀ q ∈ K, ∀ p ∈ T, |f (p 0) - f (q 0)| ≤ C * |p 0 - q 0|)
    (hK : ∀ q ∈ K, f (q 0) ≤ q 2) (hT : ∀ p ∈ T, p 2 ≤ f (p 0)) :
    ∃ η > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ K, ∀ p ∈ T, η * ε ≤ ‖p - q - ε • vertical‖ := by
  refine ⟨1 / (C + 1), by positivity, eventually_nhdsWithin_of_forall fun ε hε q hq p hp => ?_⟩
  set w := p - q - ε • vertical with hw
  have h0 : |w 0| ≤ ‖w‖ := PiLp.norm_apply_le (p := 2) w 0
  have h2 : |w 2| ≤ ‖w‖ := PiLp.norm_apply_le (p := 2) w 2
  have e0 : w 0 = p 0 - q 0 := by simp [hw, vertical]
  have e2 : w 2 = p 2 - q 2 - ε := by simp [hw, vertical]
  have h := hf q hq p hp
  rw [e0] at h0
  rw [e2] at h2
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith [abs_le.1 h2, (abs_le.1 h).2, mul_le_mul_of_nonneg_left h0 hC, hK q hq, hT p hp]

/-- The determinant of the derivative of a positive chart of space is positive. -/
lemma det_fderiv_pos {φ : E3 → E3} (hφ : IsPositiveEmbedding (standardOrientation 3) φ) (p : E3) :
    0 < (Matrix.of fun i j => fderiv ℝ φ p (EuclideanSpace.single j 1) i).det := by
  obtain ⟨h, hpos⟩ := hφ.2.2
  have hp := hpos p
  rw [Closure.differential_eq_fderiv] at hp
  exact (Closure.isPositiveFrame_std _ (fun j => fderiv ℝ φ p (EuclideanSpace.single j 1)) h).1 hp

/-- A positive chart of space keeps the Gauss integrals of disjoint loops. -/
theorem gaussLinkingIntegral_comp_chart {φ : E3 → E3}
    (hφ : IsPositiveEmbedding (standardOrientation 3) φ) {γ δ : ℝ → E3}
    (h : AreDisjointLoops γ δ) :
    gaussLinkingIntegral (φ ∘ γ) (φ ∘ δ) = gaussLinkingIntegral γ δ := by
  have hs := contDiff_of_isPositiveEmbedding hφ
  have hsd := hs.differentiable (by simp)
  have hD : Continuous (fderiv ℝ φ) := hs.continuous_fderiv (by simp)
  let Ψ : ℝ → E3 → E3 := fun s p => s • φ 0 + ∫ t in (0 : ℝ)..1, fderiv ℝ φ (t • s • p) p
  have hΨc : Continuous fun z : ℝ × E3 => Ψ z.1 z.2 :=
    (continuous_fst.smul continuous_const).add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (z : ℝ × E3) t => fderiv ℝ φ (t • z.1 • z.2) z.2)
        ((hD.comp (f := fun z : (ℝ × E3) × ℝ => z.2 • z.1.1 • z.1.2) (by fun_prop)).clm_apply
          (continuous_snd.comp continuous_fst)) 0 1)
  have hΨ0 : ∀ p, Ψ 0 p = fderiv ℝ φ 0 p := fun p => by simp [Ψ]
  have hΨs : ∀ s : ℝ, s ≠ 0 → ∀ p, Ψ s p = s • φ 0 + s⁻¹ • (φ (s • p) - φ 0) := by
    intro s hs0 p
    have e : ∫ t in (0 : ℝ)..1, fderiv ℝ φ (t • s • p) (s • p) = φ (s • p) - φ 0 := by
      have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (t • s • p))
          (fderiv ℝ φ (t • s • p) (s • p)) t := fun t =>
        (hsd _).hasFDerivAt.comp_hasDerivAt t (by simpa using (hasDerivAt_id t).smul_const (s • p))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (((hD.comp (by fun_prop)).clm_apply continuous_const).intervalIntegrable 0 1)]
      simp
    simp only [Ψ, add_right_inj]
    rw [← e, ← intervalIntegral.integral_smul]
    simp [map_smul, inv_smul_smul₀ hs0]
  have hinj : ∀ s : ℝ, Function.Injective (Ψ s) := fun s a b e => by
    rcases eq_or_ne s 0 with rfl | hs0
    · exact injective_fderiv hφ 0 (by rwa [hΨ0, hΨ0] at e)
    · rw [hΨs s hs0, hΨs s hs0] at e
      have := sub_left_injective ((smul_right_injective E3 (inv_ne_zero hs0)) (add_left_cancel e))
      exact smul_right_injective E3 hs0 (hφ.1.injective this)
  have hderiv : ∀ {c : ℝ → E3}, ContDiff ℝ 1 c → ∀ s t,
      HasDerivAt (fun t => Ψ s (c t)) (fderiv ℝ φ (s • c t) (deriv c t)) t := by
    intro c hc s t
    have hd := (hc.differentiable one_ne_zero t).hasDerivAt
    rcases eq_or_ne s 0 with rfl | hs0
    · simp only [hΨ0, zero_smul]
      exact (fderiv ℝ φ 0).hasFDerivAt.comp_hasDerivAt t hd
    · simp only [hΨs s hs0]
      have h1 := (((hsd _).hasFDerivAt.comp_hasDerivAt t (hd.const_smul s)).sub_const
        (φ 0)).const_smul s⁻¹ |>.const_add (s • φ 0)
      simpa [map_smul, inv_smul_smul₀ hs0] using h1
  have hc1 : ∀ {c : ℝ → E3}, ContDiff ℝ 1 c → ∀ s, ContDiff ℝ 1 fun t => Ψ s (c t) := by
    intro c hc s
    refine contDiff_one_iff_deriv.2 ⟨fun t => (hderiv hc s t).differentiableAt, ?_⟩
    rw [funext fun t => (hderiv hc s t).deriv]
    exact (hD.comp (f := fun t => s • c t) (hc.continuous.const_smul s)).clm_apply
      (hc.continuous_deriv le_rfl)
  have hdc : ∀ {c : ℝ → E3}, ContDiff ℝ 1 c →
      Continuous fun z : ℝ × ℝ => deriv (fun t => Ψ z.1 (c t)) z.2 := by
    intro c hc
    simp only [fun s t => (hderiv hc s t).deriv]
    exact (hD.comp (continuous_fst.smul (hc.continuous.comp continuous_snd))).clm_apply
      ((hc.continuous_deriv le_rfl).comp continuous_snd)
  have hdis : ∀ s, AreDisjointLoops (fun t => Ψ s (γ t)) fun t => Ψ s (δ t) := fun s =>
    ⟨hc1 h.contDiff_left s, hc1 h.contDiff_right s, fun t => congrArg (Ψ s) (h.periodic_left t),
      fun t => congrArg (Ψ s) (h.periodic_right t), fun a b e => h.apply_ne a b (hinj s e)⟩
  have e₁ := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun s t => Ψ s (γ t)) (Δ := fun s t => Ψ s (δ t))
    (hΨc.comp (continuous_fst.prodMk (h.contDiff_left.continuous.comp continuous_snd)))
    (hdc h.contDiff_left)
    (hΨc.comp (continuous_fst.prodMk (h.contDiff_right.continuous.comp continuous_snd)))
    (hdc h.contDiff_right) hdis 1 0
  have hΨ1 : ∀ p, Ψ 1 p = φ p := fun p => by simp [hΨs 1 one_ne_zero]
  simp only [hΨ1, hΨ0] at e₁
  refine e₁.trans ?_
  -- the linear map is joined to the identity
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => fderiv ℝ φ 0 (EuclideanSpace.single j 1) i with hM
  have hMφ : Matrix.toEuclideanCLM (𝕜 := ℝ) M = fderiv ℝ φ 0 := by
    refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext ?_)
    intro j
    ext i
    simp [hM, Matrix.mulVec_single]
  obtain ⟨P, hP⟩ := joinedIn_det_ne_zero_one (det_fderiv_pos hφ 0)
  have hPc : Continuous fun s : unitInterval => Matrix.toEuclideanCLM (𝕜 := ℝ) (P s) :=
    ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toAlgEquiv.toLinearMap
      |>.continuous_of_finiteDimensional).comp P.continuous
  have hPinj : ∀ s, Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (P s)) := fun s a b e =>
    WithLp.ofLp_injective 2 ((Matrix.mulVec_injective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hP s)))) (by
        simpa using congrArg WithLp.ofLp e))
  have hlin : ∀ {c : ℝ → E3}, ContDiff ℝ 1 c →
      ((Continuous fun z : unitInterval × ℝ => Matrix.toEuclideanCLM (𝕜 := ℝ) (P z.1) (c z.2)) ∧
        Continuous fun z : unitInterval × ℝ =>
          deriv (fun t => Matrix.toEuclideanCLM (𝕜 := ℝ) (P z.1) (c t)) z.2) := fun {c} hc => by
    refine ⟨(hPc.comp continuous_fst).clm_apply (hc.continuous.comp continuous_snd), ?_⟩
    have e : ∀ (s : unitInterval) t, deriv (fun t => Matrix.toEuclideanCLM (𝕜 := ℝ) (P s) (c t)) t =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (P s) (deriv c t) := fun s t =>
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (P s)).hasFDerivAt.comp_hasDerivAt t
        (hc.differentiable one_ne_zero t).hasDerivAt).deriv
    simp only [e]
    exact (hPc.comp continuous_fst).clm_apply ((hc.continuous_deriv le_rfl).comp continuous_snd)
  have e₂ := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun s t => Matrix.toEuclideanCLM (𝕜 := ℝ) (P s) (γ t))
    (Δ := fun s t => Matrix.toEuclideanCLM (𝕜 := ℝ) (P s) (δ t))
    (hlin h.contDiff_left).1 (hlin h.contDiff_left).2
    (hlin h.contDiff_right).1 (hlin h.contDiff_right).2
    (fun s => ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) (P s)).contDiff.comp h.contDiff_left,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (P s)).contDiff.comp h.contDiff_right,
      fun t => congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) (P s)) (h.periodic_left t),
      fun t => congrArg (Matrix.toEuclideanCLM (𝕜 := ℝ) (P s)) (h.periodic_right t),
      fun a b e => h.apply_ne a b (hPinj s e)⟩) 0 1
  simpa [P.source, P.target, hMφ, ← hM] using e₂

end Canon.Skein.LinkingForm

end
