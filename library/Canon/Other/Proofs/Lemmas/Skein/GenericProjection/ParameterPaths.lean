import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Sard
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Curves read along paths of parameters are generic for almost all coefficients

Let curves on a surface depend on a parameter in a vector space `V`, with derivative along `V`
onto the tangent plane, and let them be read along paths in `V` that depend linearly on
coefficients. For almost all coefficients the curves have no singular point where the value and
the velocity of the path are independent in the coefficients, no tangency of two points where the
values at these are, and no triple point where the three values are.

## Main results

* `Canon.Skein.null_setOf_singular`
* `Canon.Skein.null_setOf_tangent`
* `Canon.Skein.null_setOf_threefold`
-/

noncomputable section

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  {ι : Type*} {q : ι → ℝ × V → F} {A : ι → ℝ → Θ →L[ℝ] V} {J : ι → Set ℝ} {O : Set V}

/-- The curve read along the path with coefficients `θ`. -/
def parameterCurve (q : ι → ℝ × V → F) (A : ι → ℝ → Θ →L[ℝ] V) (θ : Θ) (k : ι) (t : ℝ) : F :=
  q k (t, A k t θ)

/-- Curve and time are in the domain, and the path is in the set of parameters. -/
def IsPathTime (A : ι → ℝ → Θ →L[ℝ] V) (J : ι → Set ℝ) (O : Set V) (θ : Θ) (k : ι) (t : ℝ) :
    Prop :=
  t ∈ J k ∧ A k t θ ∈ O

variable (I) in
/-- The chart coordinates at `b` of the curves. -/
def parameterCoord (q : ι → ℝ × V → F) (A : ι → ℝ → Θ →L[ℝ] V) (b : F) (k : ι) (w : Θ × ℝ) :
    E :=
  extChartAt I b (parameterCurve q A w.1 k w.2)

variable (hJ : ∀ k, IsOpen (J k)) (hO : IsOpen O) (hA : ∀ k, ContDiffOn ℝ ∞ (A k) (J k))
  (hq : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × V) I ∞ (q k) (J k ×ˢ O))
include hJ hO hA hq

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Θ] in
/-- The chart coordinates of the curves, through those of the family. -/
lemma parameterCoord_facts {b : F} {k : ι} {w : Θ × ℝ} (hw : IsPathTime A J O w.1 k w.2)
    (hb : parameterCurve q A w.1 k w.2 ∈ (extChartAt I b).source) :
    ContDiffAt ℝ ∞ (parameterCoord I q A b k) w ∧
    (∀ v, fderiv ℝ (parameterCoord I q A b k) w v =
      fderiv ℝ (fun r => extChartAt I b (q k r)) (w.2, A k w.2 w.1)
        (v.2, A k w.2 v.1 + v.2 • deriv (A k) w.2 w.1)) ∧
    mfderiv I 𝓘(ℝ, E) (extChartAt I b) (parameterCurve q A w.1 k w.2)
        (curveVelocity I (parameterCurve q A w.1 k) w.2) =
      fderiv ℝ (parameterCoord I q A b k) w (0, 1) := by
  have hqat : ContMDiffAt 𝓘(ℝ, ℝ × V) I ∞ (q k) (w.2, A k w.2 w.1) :=
    (hq k).contMDiffAt (((hJ k).prod hO).mem_nhds hw)
  have hg : ContDiffAt ℝ ∞ (fun r => extChartAt I b (q k r)) (w.2, A k w.2 w.1) :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp _ hqat)
  have hAt : ContDiffAt ℝ ∞ (A k) w.2 := (hA k).contDiffAt ((hJ k).mem_nhds hw.1)
  have hpath : ContDiffAt ℝ ∞ (fun w : Θ × ℝ => (w.2, A k w.2 w.1)) w :=
    contDiffAt_snd.prodMk ((hAt.comp w contDiffAt_snd).clm_apply contDiffAt_fst)
  have hC : ContDiffAt ℝ ∞ (parameterCoord I q A b k) w :=
    hg.comp w (f := fun w : Θ × ℝ => (w.2, A k w.2 w.1)) hpath
  refine ⟨hC, fun v => ?_, ?_⟩
  · have hA' : HasFDerivAt (A k) ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv (A k) w.2)) w.2 :=
      (hAt.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
    have hp := (hasFDerivAt_snd (𝕜 := ℝ) (E := Θ) (F := ℝ) (p := w)).prodMk
      ((hA'.comp w (hasFDerivAt_snd (𝕜 := ℝ) (E := Θ) (F := ℝ) (p := w))).clm_apply
        (hasFDerivAt_fst (𝕜 := ℝ) (E := Θ) (F := ℝ) (p := w)))
    refine (DFunLike.congr_fun
      ((hg.differentiableAt (by simp)).hasFDerivAt.comp w hp).fderiv v).trans ?_
    simp
  · have hγ : MDifferentiableAt 𝓘(ℝ) I (parameterCurve q A w.1 k) w.2 :=
      (hqat.comp w.2 (f := fun t : ℝ => (t, A k t w.1))
        (contDiffAt_id.prodMk (hAt.clm_apply contDiffAt_const)).contMDiffAt
        ).mdifferentiableAt (by simp)
    refine (mfderiv_extChartAt_curveVelocity hγ hb).trans ?_
    exact ((hC.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt w.2
      (f := fun r : ℝ => (w.1, r)) ((hasDerivAt_const w.2 w.1).prodMk (hasDerivAt_id w.2))).deriv

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Countably many charts catch all points of one curve, whatever the coefficients. -/
lemma exists_countable_parameterCharts (k : ι) :
    ∃ T : Set F, T.Countable ∧ ∀ θ t, IsPathTime A J O θ k t →
      ∃ b ∈ T, parameterCurve q A θ k t ∈ (extChartAt I b).source := by
  have hc : ContinuousOn (fun w : Θ × ℝ => (w.2, A k w.2 w.1)) (Prod.snd ⁻¹' J k) :=
    (contDiff_snd.contDiffOn.prodMk (((hA k).comp contDiff_snd.contDiffOn fun _ h => h).clm_apply
      contDiff_fst.contDiffOn)).continuousOn
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun b : F => Prod.snd ⁻¹' J k ∩ (fun w : Θ × ℝ => (w.2, A k w.2 w.1)) ⁻¹'
      ((J k ×ˢ O) ∩ q k ⁻¹' (extChartAt I b).source))
    fun b => hc.isOpen_inter_preimage ((hJ k).preimage continuous_snd)
      ((hq k).continuousOn.isOpen_inter_preimage ((hJ k).prod hO) (isOpen_extChartAt_source b))
  refine ⟨T, hT, fun θ t h => ?_⟩
  have hm : (θ, t) ∈ ⋃ b : F, Prod.snd ⁻¹' J k ∩ (fun w : Θ × ℝ => (w.2, A k w.2 w.1)) ⁻¹'
      ((J k ×ˢ O) ∩ q k ⁻¹' (extChartAt I b).source) :=
    mem_iUnion.2 ⟨parameterCurve q A θ k t, h.1, h, mem_extChartAt_source _⟩
  rw [← hcov] at hm
  obtain ⟨b, hb, hb'⟩ := mem_iUnion₂.1 hm
  exact ⟨b, hb, hb'.2.2⟩

variable (hsub : ∀ k, ∀ t ∈ J k, ∀ v ∈ O,
  Surjective (mfderiv 𝓘(ℝ, V) I (fun v => q k (t, v)) v))
include hsub

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Θ] hA in
/-- In a chart the derivative along the parameter is onto. -/
lemma exists_fderiv_parameter_eq {b : F} {k : ι} {t : ℝ} {v : V} (ht : t ∈ J k) (hv : v ∈ O)
    (hw : q k (t, v) ∈ (extChartAt I b).source) (y : E) :
    ∃ a : V, fderiv ℝ (fun r => extChartAt I b (q k r)) (t, v) (0, a) = y := by
  have hqat : ContMDiffAt 𝓘(ℝ, ℝ × V) I ∞ (q k) (t, v) :=
    (hq k).contMDiffAt (((hJ k).prod hO).mem_nhds ⟨ht, hv⟩)
  obtain ⟨u, hu⟩ := (isInvertible_mfderiv_extChartAt (I := I) hw).surjective y
  obtain ⟨a, ha⟩ := hsub k t ht v hv u
  refine ⟨a, ?_⟩
  have hc := ((contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt'
      (by rwa [← extChartAt_source I])).comp _ hqat) :
      ContDiffAt ℝ ∞ (fun r => extChartAt I b (q k r)) (t, v)).differentiableAt
        (by simp)).hasFDerivAt.comp v
    (f := fun v : V => ((t, v) : ℝ × V)) (hasFDerivAt_prodMk_right t v)
  have hm := mfderiv_comp (g := extChartAt I b) (f := fun v => q k (t, v)) v
    (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I]))
    ((hqat.comp v (f := fun v : V => ((t, v) : ℝ × V))
      ((contDiff_const.prodMk contDiff_id).contMDiff v)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hm
  rw [← hu, ← ha]
  exact (DFunLike.congr_fun hc.fderiv a).symm.trans (DFunLike.congr_fun hm a)

variable [MeasurableSpace Θ] [BorelSpace Θ] (μ : Measure Θ) [μ.IsAddHaarMeasure]
  [Countable ι] (hE : finrank ℝ E = 2)
include hE

/-- For almost all coefficients the curves are immersed wherever the value and the velocity of
the path may be prescribed. -/
theorem null_setOf_singular :
    μ {θ | ∃ k t, IsPathTime A J O θ k t ∧ Surjective ((A k t).prod (deriv (A k) t)) ∧
      curveVelocity I (parameterCurve q A θ k) t = 0} = 0 := by
  have hloc : ∀ k (b : F), μ {θ | ∃ t, IsPathTime A J O θ k t ∧
      Surjective ((A k t).prod (deriv (A k) t)) ∧
      parameterCurve q A θ k t ∈ (extChartAt I b).source ∧
      curveVelocity I (parameterCurve q A θ k) t = 0} = 0 := by
    intro k b
    let Φ : Θ × ℝ → E := fun w => fderiv ℝ (parameterCoord I q A b k) w (0, 1)
    refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ)
      (s := {w | IsPathTime A J O w.1 k w.2 ∧
        parameterCurve q A w.1 k w.2 ∈ (extChartAt I b).source ∧
        Surjective ((A k w.2).prod (deriv (A k) w.2))})
      (by simp [hE]) (fun w hw _ => ?_) fun w hw _ => ?_)
    · rintro θ ⟨t, ht, hs, hsrc, h0⟩
      refine ⟨t, ⟨ht, hsrc, hs⟩, ?_, fun h => ?_⟩
      · refine ((parameterCoord_facts hJ hO hA hq (w := (θ, t)) ht hsrc).2.2).symm.trans ?_
        show mfderiv I 𝓘(ℝ, E) (extChartAt I b) (parameterCurve q A θ k t)
          (curveVelocity I (parameterCurve q A θ k) t) = _
        erw [h0, map_zero]
        rfl
      · have := LinearMap.finrank_le_finrank_of_surjective
          (f := ((fderiv ℝ Φ (θ, t)).comp (ContinuousLinearMap.inr ℝ _ ℝ)).toLinearMap) h
        simp [hE] at this
    · exact (((parameterCoord_facts hJ hO hA hq hw.1 hw.2.1).1.fderiv_right (m := ∞)
        le_rfl).clm_apply contDiffAt_const).of_le (by simp)
    · obtain ⟨ht, hsrc, hs⟩ := hw
      intro y
      set G := fderiv ℝ (fun r => extChartAt I b (q k r)) (w.2, A k w.2 w.1)
      obtain ⟨a, ha⟩ := exists_fderiv_parameter_eq hJ hO hq hsub ht.1 ht.2 hsrc y
      obtain ⟨δ, hδ⟩ := hs (0, a)
      have hδ0 : A k w.2 δ = 0 := congrArg Prod.fst hδ
      have hδ1 : deriv (A k) w.2 δ = a := congrArg Prod.snd hδ
      refine ⟨δ, ?_⟩
      have hline : HasDerivAt (fun r : ℝ => w + r • (δ, (0 : ℝ))) (δ, (0 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (δ, (0 : ℝ))).const_add w
      have h1 := (((((parameterCoord_facts hJ hO hA hq ht hsrc).1.fderiv_right (m := ∞)
        le_rfl).clm_apply contDiffAt_const).differentiableAt (by simp) : DifferentiableAt ℝ Φ w)
          ).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      have h2 : HasDerivAt (fun r : ℝ => G (1, deriv (A k) w.2 w.1 + r • a))
          (G ((0 : ℝ), a)) 0 := by
        refine G.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk
          (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (deriv (A k) w.2 w.1))
      refine (h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))).trans ha
      have hw' : (w + r • (δ, (0 : ℝ))) = (w.1 + r • δ, w.2) := by simp [Prod.ext_iff]
      have hpt : A k w.2 (w.1 + r • δ) = A k w.2 w.1 := by simp [hδ0]
      show Φ (w + r • (δ, (0 : ℝ))) = _
      rw [hw']
      simp only [Φ]
      rw [(parameterCoord_facts hJ hO hA hq (w := (w.1 + r • δ, w.2))
        ⟨ht.1, by rw [hpt]; exact ht.2⟩ (by
          show q k (w.2, A k w.2 (w.1 + r • δ)) ∈ _
          rw [hpt]; exact hsrc)).2.1]
      simp [G, hpt, hδ1]
  choose T hT hcov using fun k => exists_countable_parameterCharts (I := I) hJ hO hA hq k
  have : ∀ k, Countable (T k) := fun k => (hT k).to_subtype
  refine measure_mono_null (fun θ hθ => ?_)
    (measure_iUnion_null fun k => measure_iUnion_null fun b : T k => hloc k b.1)
  obtain ⟨k, t, ht, hs, h0⟩ := hθ
  obtain ⟨b, hb, hmem⟩ := hcov k θ t ht
  exact mem_iUnion₂.2 ⟨k, ⟨b, hb⟩, t, ht, hs, hmem, h0⟩

/-- For almost all coefficients two points whose values of the path may be prescribed do not
touch. -/
theorem null_setOf_tangent :
    μ {θ | ∃ k l s t, IsPathTime A J O θ k s ∧ IsPathTime A J O θ l t ∧
      Surjective ((A k s).prod (A l t)) ∧ parameterCurve q A θ k s = parameterCurve q A θ l t ∧
      ¬LinearIndependent ℝ (M := E) ![curveVelocity I (parameterCurve q A θ k) s,
        curveVelocity I (parameterCurve q A θ l) t]} = 0 := by
  have hloc : ∀ k l (b : F), μ {θ | ∃ s t, IsPathTime A J O θ k s ∧ IsPathTime A J O θ l t ∧
      Surjective ((A k s).prod (A l t)) ∧ parameterCurve q A θ k s = parameterCurve q A θ l t ∧
      parameterCurve q A θ k s ∈ (extChartAt I b).source ∧
      ¬LinearIndependent ℝ (M := E) ![curveVelocity I (parameterCurve q A θ k) s,
        curveVelocity I (parameterCurve q A θ l) t]} = 0 := by
    intro k l b
    let Φ : Θ × ℝ × ℝ → E := fun w =>
      parameterCoord I q A b k (w.1, w.2.1) - parameterCoord I q A b l (w.1, w.2.2)
    let L₁ : Θ × ℝ × ℝ →L[ℝ] Θ × ℝ := (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
    let L₂ : Θ × ℝ × ℝ →L[ℝ] Θ × ℝ := (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _))
    let S : Set (Θ × ℝ × ℝ) := {w | IsPathTime A J O w.1 k w.2.1 ∧
      IsPathTime A J O w.1 l w.2.2 ∧ Surjective ((A k w.2.1).prod (A l w.2.2)) ∧
      parameterCurve q A w.1 k w.2.1 ∈ (extChartAt I b).source ∧
      parameterCurve q A w.1 l w.2.2 ∈ (extChartAt I b).source}
    have hd : ∀ w ∈ S, ContDiffAt ℝ ∞ Φ w ∧ ∀ v,
        fderiv ℝ Φ w v = fderiv ℝ (parameterCoord I q A b k) (L₁ w) (L₁ v) -
          fderiv ℝ (parameterCoord I q A b l) (L₂ w) (L₂ v) := by
      intro w hw
      have h1 := (parameterCoord_facts hJ hO hA hq (b := b) (w := L₁ w) hw.1 hw.2.2.2.1).1
      have h2 := (parameterCoord_facts hJ hO hA hq (b := b) (w := L₂ w) hw.2.1 hw.2.2.2.2).1
      refine ⟨(h1.comp w L₁.contDiff.contDiffAt).sub (h2.comp w L₂.contDiff.contDiffAt),
        fun v => ?_⟩
      have h := ((h1.differentiableAt (by simp)).hasFDerivAt.comp w L₁.hasFDerivAt).sub
        ((h2.differentiableAt (by simp)).hasFDerivAt.comp w L₂.hasFDerivAt)
      exact DFunLike.congr_fun h.fderiv v
    refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ) (s := S)
      (by simp [hE]) (fun w hw _ => (hd w hw).1.of_le (by simp)) fun w hw _ => ?_)
    · rintro θ ⟨s, t, hs, ht, hsur, he, hsrc, hli⟩
      have hsrc' : parameterCurve q A θ l t ∈ (extChartAt I b).source := he ▸ hsrc
      have hmem : (θ, s, t) ∈ S := ⟨hs, ht, hsur, hsrc, hsrc'⟩
      refine ⟨(s, t), hmem, by simp [Φ, parameterCoord, he], fun hsurj => hli ?_⟩
      set D := (fderiv ℝ Φ (θ, s, t)).comp (ContinuousLinearMap.inr ℝ Θ (ℝ × ℝ))
      have e1 : D (1, 0) = mfderiv I 𝓘(ℝ, E) (extChartAt I b) (parameterCurve q A θ k s)
          (curveVelocity I (parameterCurve q A θ k) s) := by
        refine ((hd _ hmem).2 _).trans ?_
        refine Eq.trans ?_ (parameterCoord_facts hJ hO hA hq (w := (θ, s)) hs hsrc).2.2.symm
        simp [L₁, L₂, Prod.mk_zero_zero]
      have e2 : -(D (0, 1)) = mfderiv I 𝓘(ℝ, E) (extChartAt I b) (parameterCurve q A θ l t)
          (curveVelocity I (parameterCurve q A θ l) t) := by
        refine (congrArg Neg.neg ((hd _ hmem).2 _)).trans ?_
        refine Eq.trans ?_ (parameterCoord_facts hJ hO hA hq (w := (θ, t)) ht hsrc').2.2.symm
        simp [L₁, L₂, Prod.mk_zero_zero]
      have hinj : Injective D :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
          (by simp [hE])).2 hsurj
      have h : LinearIndependent ℝ (M := E) ![D (1, 0), -(D (0, 1))] := by
        refine LinearIndependent.pair_iff.2 fun a c hac => ?_
        rw [smul_neg, ← neg_smul, ← map_smul, ← map_smul, ← map_add] at hac
        simpa using (injective_iff_map_eq_zero D).1 hinj _ hac
      rw [e1, e2] at h
      revert h
      generalize curveVelocity I (parameterCurve q A θ k) s = a
      generalize curveVelocity I (parameterCurve q A θ l) t = c
      revert a c
      rw [← he]
      exact fun a c h => (linearIndependent_extChartAt_pair_iff hsrc a c).1 h
    · obtain ⟨hs, ht, hsur, hsrc, hsrc'⟩ := hw
      intro y
      obtain ⟨a, ha⟩ := exists_fderiv_parameter_eq hJ hO hq hsub hs.1 hs.2 hsrc y
      obtain ⟨δ, hδ⟩ := hsur (a, 0)
      have h1 : A k w.2.1 δ = a := congrArg Prod.fst hδ
      have h2 : A l w.2.2 δ = 0 := congrArg Prod.snd hδ
      refine ⟨δ, ((hd w ⟨hs, ht, hsur, hsrc, hsrc'⟩).2 (δ, 0)).trans ?_⟩
      show fderiv ℝ (parameterCoord I q A b k) (w.1, w.2.1) (δ, 0) -
        fderiv ℝ (parameterCoord I q A b l) (w.1, w.2.2) (δ, 0) = y
      rw [(parameterCoord_facts hJ hO hA hq (w := (w.1, w.2.1)) hs hsrc).2.1,
        (parameterCoord_facts hJ hO hA hq (w := (w.1, w.2.2)) ht hsrc').2.1]
      simpa [h1, h2, Prod.mk_zero_zero] using ha
  choose T hT hcov using fun k => exists_countable_parameterCharts (I := I) hJ hO hA hq k
  have : ∀ k, Countable (T k) := fun k => (hT k).to_subtype
  refine measure_mono_null (fun θ hθ => ?_) (measure_iUnion_null fun k =>
    measure_iUnion_null fun l => measure_iUnion_null fun b : T k => hloc k l b.1)
  obtain ⟨k, l, s, t, hs, ht, hsur, he, hli⟩ := hθ
  obtain ⟨b, hb, hmem⟩ := hcov k θ s hs
  exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨l, mem_iUnion.2
    ⟨⟨b, hb⟩, s, t, hs, ht, hsur, he, hmem, hli⟩⟩⟩

/-- For almost all coefficients three points whose values of the path may be prescribed do not
meet. -/
theorem null_setOf_threefold :
    μ {θ | ∃ k l m s t u, IsPathTime A J O θ k s ∧ IsPathTime A J O θ l t ∧
      IsPathTime A J O θ m u ∧ Surjective ((A k s).prod ((A l t).prod (A m u))) ∧
      parameterCurve q A θ k s = parameterCurve q A θ l t ∧
      parameterCurve q A θ k s = parameterCurve q A θ m u} = 0 := by
  have hloc : ∀ k l m (b : F), μ {θ | ∃ s t u, IsPathTime A J O θ k s ∧
      IsPathTime A J O θ l t ∧ IsPathTime A J O θ m u ∧
      Surjective ((A k s).prod ((A l t).prod (A m u))) ∧
      parameterCurve q A θ k s = parameterCurve q A θ l t ∧
      parameterCurve q A θ k s = parameterCurve q A θ m u ∧
      parameterCurve q A θ k s ∈ (extChartAt I b).source} = 0 := by
    intro k l m b
    let Φ : Θ × ℝ × ℝ × ℝ → E × E := fun w =>
      (parameterCoord I q A b k (w.1, w.2.1) - parameterCoord I q A b l (w.1, w.2.2.1),
        parameterCoord I q A b k (w.1, w.2.1) - parameterCoord I q A b m (w.1, w.2.2.2))
    let pr : Θ × ℝ × ℝ × ℝ →L[ℝ] Θ := ContinuousLinearMap.fst ℝ _ _
    let ρ : Θ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _)
    let L₁ := pr.prod ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ _ _))
    let L₂ := pr.prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ρ)
    let L₃ := pr.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ρ)
    let S : Set (Θ × ℝ × ℝ × ℝ) := {w | IsPathTime A J O w.1 k w.2.1 ∧
      IsPathTime A J O w.1 l w.2.2.1 ∧ IsPathTime A J O w.1 m w.2.2.2 ∧
      Surjective ((A k w.2.1).prod ((A l w.2.2.1).prod (A m w.2.2.2))) ∧
      parameterCurve q A w.1 k w.2.1 ∈ (extChartAt I b).source ∧
      parameterCurve q A w.1 l w.2.2.1 ∈ (extChartAt I b).source ∧
      parameterCurve q A w.1 m w.2.2.2 ∈ (extChartAt I b).source}
    have hd : ∀ w ∈ S, ContDiffAt ℝ ∞ Φ w ∧ ∀ v, fderiv ℝ Φ w v =
        (fderiv ℝ (parameterCoord I q A b k) (L₁ w) (L₁ v) -
            fderiv ℝ (parameterCoord I q A b l) (L₂ w) (L₂ v),
          fderiv ℝ (parameterCoord I q A b k) (L₁ w) (L₁ v) -
            fderiv ℝ (parameterCoord I q A b m) (L₃ w) (L₃ v)) := by
      intro w hw
      obtain ⟨p1, p2, p3, -, s1, s2, s3⟩ := hw
      have h1 := (parameterCoord_facts hJ hO hA hq (b := b) (w := L₁ w) p1 s1).1
      have h2 := (parameterCoord_facts hJ hO hA hq (b := b) (w := L₂ w) p2 s2).1
      have h3 := (parameterCoord_facts hJ hO hA hq (b := b) (w := L₃ w) p3 s3).1
      refine ⟨((h1.comp w L₁.contDiff.contDiffAt).sub (h2.comp w L₂.contDiff.contDiffAt)).prodMk
        ((h1.comp w L₁.contDiff.contDiffAt).sub (h3.comp w L₃.contDiff.contDiffAt)), fun v => ?_⟩
      have h := (((h1.differentiableAt (by simp)).hasFDerivAt.comp w L₁.hasFDerivAt).sub
        ((h2.differentiableAt (by simp)).hasFDerivAt.comp w L₂.hasFDerivAt)).prodMk
        (((h1.differentiableAt (by simp)).hasFDerivAt.comp w L₁.hasFDerivAt).sub
          ((h3.differentiableAt (by simp)).hasFDerivAt.comp w L₃.hasFDerivAt))
      exact DFunLike.congr_fun h.fderiv v
    refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ) (s := S)
      (by simp [hE]) (fun w hw _ => (hd w hw).1.of_le (by simp)) fun w hw _ => ?_)
    · rintro θ ⟨s, t, u, h1, h2, h3, hsur, e1, e2, hsrc⟩
      refine ⟨(s, t, u), ⟨h1, h2, h3, hsur, hsrc, e1 ▸ hsrc, e2 ▸ hsrc⟩,
        by simp [Φ, parameterCoord, ← e1, ← e2], fun h => ?_⟩
      have := LinearMap.finrank_le_finrank_of_surjective
        (f := ((fderiv ℝ Φ (θ, s, t, u)).comp (ContinuousLinearMap.inr ℝ _ _)).toLinearMap) h
      simp [hE] at this
    · obtain ⟨p1, p2, p3, hsur, s1, s2, s3⟩ := hw
      rintro ⟨y, z⟩
      obtain ⟨a, ha⟩ := exists_fderiv_parameter_eq hJ hO hq hsub p2.1 p2.2 s2 (-y)
      obtain ⟨c, hc⟩ := exists_fderiv_parameter_eq hJ hO hq hsub p3.1 p3.2 s3 (-z)
      obtain ⟨δ, hδ⟩ := hsur (0, a, c)
      have d1 : A k w.2.1 δ = 0 := congrArg Prod.fst hδ
      have d2 : A l w.2.2.1 δ = a := congrArg (fun x => x.2.1) hδ
      have d3 : A m w.2.2.2 δ = c := congrArg (fun x => x.2.2) hδ
      refine ⟨δ, ((hd w ⟨p1, p2, p3, hsur, s1, s2, s3⟩).2 (δ, 0)).trans ?_⟩
      show (fderiv ℝ (parameterCoord I q A b k) (w.1, w.2.1) (δ, 0) -
          fderiv ℝ (parameterCoord I q A b l) (w.1, w.2.2.1) (δ, 0),
        fderiv ℝ (parameterCoord I q A b k) (w.1, w.2.1) (δ, 0) -
          fderiv ℝ (parameterCoord I q A b m) (w.1, w.2.2.2) (δ, 0)) = (y, z)
      rw [(parameterCoord_facts hJ hO hA hq (w := (w.1, w.2.1)) p1 s1).2.1,
        (parameterCoord_facts hJ hO hA hq (w := (w.1, w.2.2.1)) p2 s2).2.1,
        (parameterCoord_facts hJ hO hA hq (w := (w.1, w.2.2.2)) p3 s3).2.1]
      simp only [zero_smul, add_zero, d1, d2, d3, Prod.mk_zero_zero, map_zero, zero_sub, ha, hc,
        neg_neg]
  choose T hT hcov using fun k => exists_countable_parameterCharts (I := I) hJ hO hA hq k
  have : ∀ k, Countable (T k) := fun k => (hT k).to_subtype
  refine measure_mono_null (fun θ hθ => ?_) (measure_iUnion_null fun k =>
    measure_iUnion_null fun l => measure_iUnion_null fun m =>
      measure_iUnion_null fun b : T k => hloc k l m b.1)
  obtain ⟨k, l, m, s, t, u, h1, h2, h3, hsur, e1, e2⟩ := hθ
  obtain ⟨b, hb, hmem⟩ := hcov k θ s h1
  exact mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨m, mem_iUnion.2
    ⟨⟨b, hb⟩, s, t, u, h1, h2, h3, hsur, e1, e2, hmem⟩⟩⟩⟩

end Canon.Skein

end
