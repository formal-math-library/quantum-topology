import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Variation
import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Theorem
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorPush
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.PerturbedFamily
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Every framed link can be moved to one with a regular shadow

Along a submersion onto a surface every framed link is isotopic to one in the interior whose
shadow is regular: a generic small perturbation will do, and it changes the variations of finitely
many given functions by as little as desired.
-/

noncomputable section

open Set Filter Function MeasureTheory Bundle Topology
open scoped Manifold ContDiff

namespace Canon.FramedLink

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

/-- For a smooth family of functions of one variable the integral of the absolute value of the
derivative over the unit interval depends continuously on the parameter. -/
private lemma continuousAt_integral_abs_deriv {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {U : Set Θ} (hU : IsOpen U) {θ₀ : Θ} (h₀ : θ₀ ∈ U) {Φ : Θ × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ (U ×ˢ univ)) :
    ContinuousAt (fun θ => ∫ t in (0 : ℝ)..1, |deriv (fun s => Φ (θ, s)) t|) θ₀ := by
  have hop : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hf : Continuous fun z : U × ℝ => fderiv ℝ Φ ((z.1 : Θ), z.2) ((0 : Θ), (1 : ℝ)) :=
    ((hΦ.continuousOn_fderiv_of_isOpen hop (by simp)).comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun z => ⟨z.1.2, trivial⟩).clm_apply continuous_const
  have hcont : Continuous fun z : U × ℝ => |deriv (fun s => Φ ((z.1 : Θ), s)) z.2| := by
    refine (continuous_abs.comp hf).congr fun z => ?_
    have hd : DifferentiableAt ℝ Φ ((z.1 : Θ), z.2) :=
      (hΦ.contDiffAt (hop.mem_nhds ⟨z.1.2, trivial⟩)).differentiableAt (by simp)
    rw [comp_apply, ← (hd.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 (z.1 : Θ)).prodMk (hasDerivAt_id z.2))).deriv]
    rfl
  exact ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (θ : U) (t : ℝ) => |deriv (fun s => Φ ((θ : Θ), s)) t|) hcont 0 1))
    (hU.mem_nhds h₀)

/-- Along a submersion onto a surface a framed link in the interior is isotopic to one in the
interior with a regular shadow along which given smooth functions vary at most `ε` more. -/
theorem exists_isIsotopic_isRegularShadow_variation_lt (hE : Module.finrank ℝ E = 2) {p : M → F}
    (hp : ContMDiff J I ∞ p)
    (hsub : ∀ x, J.IsInteriorPoint x → Surjective (mfderiv J I p x))
    (hint : ∀ x, J.IsInteriorPoint x → I.IsInteriorPoint (p x)) (L₀ : FramedLink J M)
    (h₀ : ∀ i t, J.IsInteriorPoint (L₀.curve i t)) {κ : Type*} [Finite κ] {g : κ → M → ℝ}
    (hg : ∀ k, ContMDiff J 𝓘(ℝ) ∞ (g k)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ L' : FramedLink J M, L₀.IsIsotopic L' ∧ L'.IsRegularShadow I p ∧
      (∀ i t, J.IsInteriorPoint (L'.curve i t)) ∧
      ∀ k, L'.variation (g k) < L₀.variation (g k) + ε₀ := by
  obtain ⟨m, comp, box, V, Q, K, hQ, -, -, -, hsurj⟩ := exists_isPerturbation_cover
    (Φ := fun i (r : ℝ × ℝ) => L₀.band i r.2)
    (fun i => (L₀.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff)
    (fun i s t => L₀.isFramedLinkBand.periodic i t) (fun i r => h₀ i r.2) {univ}
    (fun U hU => by rw [mem_singleton_iff.1 hU]; exact isOpen_univ)
    fun y _ => ⟨univ, rfl, trivial⟩
  let G : Fin L₀.numComponents → (Fin L₀.numComponents → Fin 3 → Fin m → E') × ℝ →
      TangentBundle J M := fun i w => Q i ((0, w.2), trigPath (w.1 i) w.2)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (eventually_trigPath_mem (n := L₀.numComponents) (hQ.isOpen.mem_nhds hQ.zero_mem))
  have hG : ∀ i, ContMDiffOn 𝓘(ℝ, (Fin L₀.numComponents → Fin 3 → Fin m → E') × ℝ) J.tangent ∞
      (G i) (Metric.ball 0 ε ×ˢ univ) := fun i =>
    (hQ.smooth i).comp ((contDiff_const.prodMk contDiff_snd).prodMk (contDiff_trigPath.comp
      ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L₀.numComponents =>
        Fin 3 → Fin m → E') i).contDiff).comp contDiff_fst).prodMk
          contDiff_snd))).contMDiff.contMDiffOn
      fun w hw => ⟨trivial, hball hw.1 i w.2⟩
  have hper : ∀ i θ, Periodic (fun t => G i (θ, t)) 1 := fun i θ t => by
    show Q i ((0, t + 1), trigPath (θ i) (t + 1)) = Q i ((0, t), trigPath (θ i) t)
    rw [periodic_trigPath (θ i) t]
    exact hQ.periodic i 0 _ t
  have hzero : ∀ i t, G i (0, t) = L₀.band i t := fun i t => by
    simp [G, trigPath, hQ.apply_zero]
  have hvar : ∀ᶠ θ in 𝓝 0, ∀ k,
      ∑ i, ∫ t in (0 : ℝ)..1, |deriv (fun s => g k (G i (θ, s)).proj) t| <
        L₀.variation (g k) + ε₀ := by
    refine eventually_all.2 fun k => ?_
    have h : ContinuousAt
        (fun θ => ∑ i, ∫ t in (0 : ℝ)..1, |deriv (fun s => g k (G i (θ, s)).proj) t|) 0 := by
      refine tendsto_finsetSum _ fun i _ => ?_
      exact (continuousAt_integral_abs_deriv Metric.isOpen_ball (Metric.mem_ball_self hε)
        (contMDiffOn_iff_contDiffOn.1 (((hg k).comp (Bundle.contMDiff_proj _)).comp_contMDiffOn
          (hG i)))).tendsto
    refine h.eventually (gt_mem_nhds ?_)
    simp only [hzero]
    exact lt_add_of_pos_right _ hε₀
  obtain ⟨δ, hδ, hband⟩ := Metric.eventually_nhds_iff_ball.1
    (((eventually_isFramedLinkBand Metric.isOpen_ball hG (fun i θ _ => hper i θ)
      (Metric.mem_ball_self hε) (by simpa only [hzero] using L₀.isFramedLinkBand)).and
      (Metric.ball_mem_nhds 0 hε)).and hvar)
  let _ : MeasurableSpace (Fin L₀.numComponents → Fin 3 → Fin m → E') := borel _
  have : BorelSpace (Fin L₀.numComponents → Fin 3 → Fin m → E') := ⟨rfl⟩
  obtain ⟨θ, hθ, hgood⟩ := exists_mem_notMem_of_null Measure.addHaar Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hδ⟩ (null_setOf_not_isRegularShadow (I := I) hE hp
      (Q := fun i (r : ℝ × (Fin m → E')) => Q i ((0, r.1), r.2)) hQ.isOpen
      (fun i => (hQ.smooth i).comp
        ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
        fun r hr => ⟨trivial, hr.2⟩)
      (fun i t v hv => hint _ (hQ.interior i (0, t) v hv))
      (fun i t v hv => by
        have hg : MDifferentiableAt 𝓘(ℝ, Fin m → E') J (fun w => (Q i ((0, t), w)).proj) v :=
          ((Bundle.contMDiff_proj (IB := J) (TangentSpace J : M → Type _)).contMDiffAt.comp v
            (((hQ.smooth i).contMDiffAt ((isOpen_univ.prod hQ.isOpen).mem_nhds
              (⟨trivial, hv⟩ : ((0, t), v) ∈ univ ×ˢ V))).comp v
              (contDiff_prodMk_right (0, t)).contMDiff.contMDiffAt)).mdifferentiableAt (by simp)
        rw [show (fun w => p (Q i ((0, t), w)).proj) = p ∘ fun w => (Q i ((0, t), w)).proj from rfl,
          mfderiv_comp v ((hp _).mdifferentiableAt (by simp)) hg]
        exact (hsub _ (hQ.interior i (0, t) v hv)).comp
          (hsurj i (0, t) (by simp) v hv))
      Measure.addHaar)
  have hmem : ∀ a : ℝ, Real.smoothTransition a • θ ∈ Metric.ball 0 δ := fun a =>
    (convex_ball 0 δ).smul_mem_of_zero_mem (Metric.mem_ball_self hδ) hθ
      ⟨Real.smoothTransition.nonneg a, Real.smoothTransition.le_one a⟩
  have hΨ : IsSmoothFamily fun i (r : ℝ × ℝ) => G i (Real.smoothTransition r.1 • θ, r.2) :=
    ⟨fun i => (hG i).comp_contMDiff
      (((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const).prodMk
        contDiff_snd).contMDiff fun r => ⟨(hband _ (hmem r.1)).1.2, trivial⟩,
      fun a => (hband _ (hmem a)).1.1⟩
  have hcoef : ∀ i t, trigPath (θ i) t ∈ V := hball (hband θ hθ).1.2
  have hreg : ∀ h : IsFramedLinkBand fun i t => G i (θ, t),
      (⟨_, _, h⟩ : FramedLink J M).IsRegularShadow I p := fun h =>
    by_contra fun hc => hgood ⟨hcoef, h, hc⟩
  have e0 : L₀.IsIsotopic (hΨ.member 0) :=
    isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => by
      simp [IsSmoothFamily.member, hzero]
      rfl
  have e1 : (hΨ.member 1).IsIsotopic ⟨_, _, (hband θ hθ).1.1⟩ :=
    isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => by
      simp [IsSmoothFamily.member]
      rfl
  exact ⟨_, Relation.EqvGen.trans _ _ _ e0 (Relation.EqvGen.trans _ _ _ hΨ.isIsotopic e1), hreg _,
    fun i t => hQ.interior i (0, t) _ (hcoef i t), fun k => (hband θ hθ).2 k⟩

/-- Along a submersion onto a surface every framed link is isotopic to one in the interior with
a regular shadow. -/
theorem exists_isIsotopic_isRegularShadow_of_submersion (hE : Module.finrank ℝ E = 2) {p : M → F}
    (hp : ContMDiff J I ∞ p)
    (hsub : ∀ x, J.IsInteriorPoint x → Surjective (mfderiv J I p x))
    (hint : ∀ x, J.IsInteriorPoint x → I.IsInteriorPoint (p x)) (L : FramedLink J M) :
    ∃ L' : FramedLink J M, L.IsIsotopic L' ∧ L'.IsRegularShadow I p ∧
      ∀ i t, J.IsInteriorPoint (L'.curve i t) := by
  obtain ⟨L₀, hiso, h₀⟩ := exists_isIsotopic_interior L
  obtain ⟨L', hiso', hr, hi, -⟩ := exists_isIsotopic_isRegularShadow_variation_lt hE hp hsub hint
    L₀ h₀ (κ := Fin 0) (g := fun k => k.elim0) (fun k => k.elim0) one_pos
  exact ⟨L', Relation.EqvGen.trans _ _ _ hiso hiso', hr, hi⟩

end Canon.FramedLink

end
