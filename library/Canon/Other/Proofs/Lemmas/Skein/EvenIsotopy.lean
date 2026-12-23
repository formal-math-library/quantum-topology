import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Skein.DiagramIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Parity
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Transverse
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Evenness is an invariant of isotopy

The levels of a band around a curve near its core are simple closed curves, and almost all of them
are transverse to a given diagram. So an even diagram winds evenly under the map dual to any
curve, and as windings do not change under isotopy, a diagram isotopic to an even one is even.

## Main results

* `Canon.SimpleDiagram.IsEven.of_isIsotopic`
-/

noncomputable section

open Set Function MeasureTheory
open scoped Manifold ContDiff

namespace Canon

namespace Band

/-- Between `-1/2` and `1/2` the phase takes every value once. -/
lemma phase_eq_phase_iff {s s' : ℝ} (hs : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    phase s' = phase s ↔ s' = s := by
  refine ⟨fun h => ?_, congrArg phase⟩
  have h0 : 0 < step s := Real.smoothTransition.pos_of_pos (by linarith [hs.1])
  have h1 : step s < 1 := Real.smoothTransition.lt_one_of_lt_one (by linarith [hs.2])
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h' : step s' = step s + m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have ha : (-1 : ℝ) < m := by linarith [show 0 ≤ step s' from Real.smoothTransition.nonneg _]
  have hb : (m : ℝ) < 1 := by linarith [show step s' ≤ 1 from Real.smoothTransition.le_one _]
  have ha' : -1 < m := by exact_mod_cast ha
  have hb' : m < 1 := by exact_mod_cast hb
  obtain rfl : m = 0 := by omega
  rw [Int.cast_zero, add_zero] at h'
  by_cases hs' : s' ∈ Icc (-(1 / 2) : ℝ) (1 / 2)
  · have := smoothTransition_strictMonoOn.injOn
      (⟨by linarith [hs'.1], by linarith [hs'.2]⟩ : s' + 1 / 2 ∈ Icc (0 : ℝ) 1)
      (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s + 1 / 2 ∈ Icc (0 : ℝ) 1) h'
    linarith
  · obtain ⟨k, hk⟩ := exists_step_eq hs'
    rw [hk] at h'
    rw [← h'] at h0 h1
    have hk0 : 0 < k := by exact_mod_cast h0
    have hk1 : k < 1 := by exact_mod_cast h1
    omega

end Band

namespace IsAnnularBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : ℝ × ℝ → M}

/-- A level of a band is a simple closed curve. -/
def levelCurve (he : IsAnnularBand I e) (s : ℝ) : SimpleClosedCurve I M where
  toFun t := e (t, s)
  contMDiff_toFun := he.contMDiff.comp (contDiff_id.prodMk contDiff_const).contMDiff
  periodic t := he.periodic t s
  injective_mod a b h := (he.injective_mod (a, s) (b, s) h).2
  immersion t h := by
    have hd : HasFDerivAt (fun u : ℝ => (u, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const s t)
    have hc := mfderiv_comp t (f := fun u : ℝ => (u, s)) (g := e)
      (he.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at hc
    rw [show (fun t => e (t, s)) = e ∘ fun u : ℝ => (u, s) from rfl, hc] at h
    have := (he.bijective_mfderiv (t, s)).1 (h.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst this : (1 : ℝ) = 0)

/-- Between `-1/2` and `1/2` the dual map takes each value exactly on one level. -/
lemma dualMap_eq_phase_iff (he : IsAnnularBand I e) {s : ℝ} (hs : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    {x : M} : dualMap e x = Band.phase s ↔ x ∈ (he.levelCurve s).range := by
  constructor
  · intro h
    by_cases hx : x ∈ range e
    · obtain ⟨⟨a, b⟩, rfl⟩ := hx
      rw [he.dualMap_apply, Band.phase_eq_phase_iff hs] at h
      exact ⟨a, congrArg e (Prod.ext rfl h.symm)⟩
    · rw [dualMap, extend_apply' _ _ _ hx] at h
      obtain ⟨k, hk⟩ := Band.exists_step_eq (s := 1) (by norm_num)
      have h1 : Band.phase 1 = 1 := Band.phase_of_notMem_Icc (by norm_num)
      have := (Band.phase_eq_phase_iff hs).1 (h1.trans h)
      linarith [hs.2]
  · rintro ⟨t, rfl⟩
    exact he.dualMap_apply (t, s)

end IsAnnularBand

/-- A point of the circle on the real line is `1` or `-1`. -/
lemma eq_one_or_eq_exp_pi_of_im_eq_zero {w : Circle} (hw : (w : ℂ).im = 0) :
    w = 1 ∨ w = Circle.exp Real.pi := by
  have hn := Circle.norm_coe w
  rw [← Complex.abs_re_eq_norm.2 hw] at hn
  rcases (abs_eq zero_le_one).1 hn with hr | hr
  · exact .inl (Circle.coe_inj.1 (Complex.ext (by simp [hr]) (by simp [hw])))
  · refine .inr (Circle.coe_inj.1 (Complex.ext ?_ ?_)) <;> simp [hr, hw, Circle.coe_exp]

/-- The values of a differentiable function at the zeros of its derivative form a null set. -/
theorem volume_image_deriv_eq_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    volume (f '' {t | deriv f t = 0}) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv f t))
    (fun t _ => (hf t).hasDerivAt.hasFDerivAt.hasFDerivWithinAt) fun t ht => by
      rw [show deriv f t = 0 from ht]
      simp [ContinuousLinearMap.det]

namespace SimpleDiagram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E F] [IsManifold 𝓘(ℝ, E) ∞ F]

/-- An even diagram winds evenly under the map dual to a band. -/
theorem IsEven.windingSign_dualMap {D : SimpleDiagram 𝓘(ℝ, E) F} (hD : D.IsEven)
    {e : ℝ × ℝ → F} (he : IsAnnularBand 𝓘(ℝ, E) e) :
    D.flatLift.windingSign (fun x => IsAnnularBand.dualMap e x.1) = 1 := by
  set q := IsAnnularBand.dualMap e
  have hq : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℂ) fun x => (q x : ℂ) :=
    he.contMDiff_dualMap.mdifferentiable (by simp)
  let g : Fin D.numComponents → ℝ → ℝ := fun i t => (q (D.component i t) : ℂ).im
  have hg : ∀ i, Differentiable ℝ (g i) := fun i t =>
    Complex.imCLM.differentiableAt.comp t
      ((D.component i).hasDerivAt_comp_velocity hq t).differentiableAt
  let N : Set ℝ := ⋃ i, g i '' {t | deriv (g i) t = 0}
  have hN : volume N = 0 := measure_iUnion_null fun i => volume_image_deriv_eq_zero (hg i)
  let h : ℝ → ℝ := fun s => (Band.phase s : ℂ).im
  have h0 : h 0 = 0 := by
    simp [h, Band.phase_eq_exp_pi_iff.2 rfl, Circle.coe_exp, Complex.exp_pi_mul_I]
  have h8 : h (1 / 8) ≠ 0 := fun h8 => by
    rcases eq_one_or_eq_exp_pi_of_im_eq_zero h8 with h1 | h1
    · rw [← Band.phase_of_notMem_Icc (s := 1) (by norm_num), eq_comm,
        Band.phase_eq_phase_iff (by norm_num)] at h1
      norm_num at h1
    · rw [Band.phase_eq_exp_pi_iff] at h1
      norm_num at h1
  obtain ⟨y, hy, hyN⟩ : ∃ y ∈ uIcc (h 0) (h (1 / 8)), y ∉ N := by
    by_contra hall
    push Not at hall
    have := measure_mono_null hall hN
    rw [Real.volume_interval, ENNReal.ofReal_eq_zero, h0, sub_zero] at this
    exact h8 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
  have hcont : Continuous h := Complex.continuous_im.comp Band.contDiff_phase.continuous
  obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc hcont.continuousOn hy
  rw [uIcc_of_le (by norm_num)] at hs
  have hs' : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set β := he.levelCurve s
  have hqc : ∀ x, q x = Band.phase s ↔ x ∈ β.range := fun _ => he.dualMap_eq_phase_iff hs'
  have hreg : ∀ i t, q (D.component i t) = Band.phase s →
      deriv (fun u => (q (D.component i u) : ℂ)) t ≠ 0 := fun i t ht hd => by
    refine hyN (mem_iUnion.2 ⟨i, t, ?_, by simp only [g, h, ht]⟩)
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      ((D.component i).hasDerivAt_comp_velocity hq t).differentiableAt.hasDerivAt
    rw [hd, map_zero] at this
    exact this.deriv
  have hβ : ∀ i, (D.component i).IsTransverse β := fun i => by
    refine (SimpleClosedCurve.isTransverse_iff_linearIndependent (Fact.out)).2 fun t u htu => ?_
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hβ0 := (β.hasDerivAt_comp_velocity hq u).unique
      ((hasDerivAt_const u (Band.phase s : ℂ)).congr_of_eventuallyEq
        (.of_forall fun v => congrArg (fun z : Circle => (z : ℂ)) ((hqc _).2 ⟨v, rfl⟩)))
    have hne := hreg i t (((hqc _).2 ⟨u, htu.symm⟩))
    rw [((D.component i).hasDerivAt_comp_velocity hq t).deriv] at hne
    rw [← htu] at hβ0
    let L : E →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) (D.component i t)
    have hL : a • L ((D.component i).velocity t) + b • L (β.velocity u) = 0 := by
      rw [← map_smul, ← map_smul, ← map_add, hab, map_zero]
    rw [show L (β.velocity u) = 0 from hβ0, smul_zero, add_zero] at hL
    have ha : a = 0 := (smul_eq_zero.1 hL).resolve_right hne
    refine ⟨ha, (smul_eq_zero.1 ?_).resolve_right (β.immersion u)⟩
    show b • β.velocity u = 0
    simpa [ha] using hab
  rw [D.windingSign_eq_neg_one_pow_ncard_inter hq hqc hreg, (hD β hβ).neg_one_pow]

/-- A diagram isotopic to an even diagram on an oriented surface is even. -/
theorem IsEven.of_isIsotopic (o : ManifoldOrientation 𝓘(ℝ, E) F)
    {D D' : SimpleDiagram 𝓘(ℝ, E) F} (hD : D.IsEven) (h : D.IsIsotopic D') : D'.IsEven := by
  intro β hβ
  obtain ⟨e, he, hcore, -⟩ := β.exists_band o (Module.finBasis ℝ (ℝ × ℝ)).orientation
  have hq : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℂ) fun x => (IsAnnularBand.dualMap e x : ℂ) :=
    he.contMDiff_dualMap.mdifferentiable (by simp)
  have hqc : ∀ x, IsAnnularBand.dualMap e x = Circle.exp Real.pi ↔ x ∈ β.range := fun x => by
    rw [he.dualMap_eq_exp_pi_iff]
    exact exists_congr fun t => by rw [hcore]
  have hdq : ∀ x ∈ β.range,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => (IsAnnularBand.dualMap e y : ℂ)) x ≠ 0 := by
    rintro _ ⟨u, rfl⟩
    rw [← hcore u]
    exact he.mfderiv_dualMap_ne_zero u
  have hc : Continuous fun x : F × openUnitInterval => IsAnnularBand.dualMap e x.1 :=
    (continuous_induced_rng.2 (hq.continuous)).comp continuous_fst
  have key := D'.windingSign_eq_neg_one_pow_ncard_inter hq hqc
    (D'.deriv_comp_ne_zero_of_isTransverse hq hqc hdq hβ)
  rw [← FramedLink.windingSign_eq_of_isIsotopic hc h.flatLift, hD.windingSign_dualMap he] at key
  rcases Nat.even_or_odd (D'.support ∩ β.range).ncard with he' | ho
  · exact he'
  · rw [ho.neg_one_pow] at key
    exact absurd key (by decide)

/-- Evenness depends only on the isotopy class of a diagram on an oriented surface. -/
theorem isEven_congr (o : ManifoldOrientation 𝓘(ℝ, E) F) {D D' : SimpleDiagram 𝓘(ℝ, E) F}
    (h : D.IsIsotopic D') : D.IsEven ↔ D'.IsEven :=
  ⟨fun hD => hD.of_isIsotopic o h, fun hD => hD.of_isIsotopic o h.symm⟩

end SimpleDiagram

end Canon
