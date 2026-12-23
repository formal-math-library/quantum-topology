import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

/-!
# Blending two strips along a straight segment

Two orientation preserving maps of the plane that carry the ends of a straight axis to a straight
line affinely extend to one along the whole axis: near the ends it agrees with them, and on a
neighbourhood of the axis it is injective, smooth and orientation preserving.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

/-- A point of the horizontal axis. -/
abbrev axisPoint (t : ℝ) : Plane := !₂[t, 0]

/-- The unit vector along the axis. -/
abbrev axisVec : Plane := EuclideanSpace.single 0 1

/-- The unit vector across the axis. -/
abbrev crossVec : Plane := EuclideanSpace.single 1 1

theorem axisPoint_eq_smul (t : ℝ) : axisPoint t = t • axisVec := by
  ext i; fin_cases i <;> simp [axisVec]

theorem continuous_axisPoint : Continuous axisPoint := by
  simp only [funext axisPoint_eq_smul]; fun_prop

/-- If a map carries the axis near a point affinely to a line, its derivative carries the unit
vector along the axis to the velocity of that line. -/
theorem fderiv_axisVec {f : Plane → Plane} {t : ℝ} {p₀ u : Plane}
    (hf : DifferentiableAt ℝ f (axisPoint t))
    (h : ∀ᶠ s in 𝓝 t, f (axisPoint s) = p₀ + s • u) :
    fderiv ℝ f (axisPoint t) axisVec = u := by
  have h1 : HasDerivAt axisPoint axisVec t := by
    simp only [funext axisPoint_eq_smul]
    simpa using (hasDerivAt_id t).smul_const axisVec
  have h2 := hf.hasFDerivAt.comp_hasDerivAt t h1
  have h3 : HasDerivAt (f ∘ axisPoint) u t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ (f := fun s => p₀ + s • u) h
    simpa using ((hasDerivAt_id t).smul_const u).const_add p₀
  exact h2.unique h3

theorem det_fderiv_eq_area {f : Plane → Plane} {p : Plane} :
    LinearMap.det (fderiv ℝ f p).toLinearMap =
      area (fderiv ℝ f p axisVec) (fderiv ℝ f p crossVec) :=
  det_eq_area _

/-- The straight middle strip along the line `p₀ + t • u`. -/
def middleStrip (p₀ u : Plane) (p : Plane) : Plane :=
  p₀ + p 0 • u + p 1 • !₂[-u 1, u 0]

theorem contDiff_middleStrip (p₀ u : Plane) : ContDiff ℝ ∞ (middleStrip p₀ u) := by
  unfold middleStrip; fun_prop

theorem area_fderiv_middleStrip {p₀ u : Plane} (hu : u ≠ 0) (t : ℝ) :
    0 < area u (fderiv ℝ (middleStrip p₀ u) (axisPoint t) crossVec) := by
  have h : HasFDerivAt (middleStrip p₀ u)
      ((EuclideanSpace.proj (0 : Fin 2)).smulRight u +
        (EuclideanSpace.proj (1 : Fin 2)).smulRight !₂[-u 1, u 0]) (axisPoint t) :=
    (((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.smul_const u).const_add
      p₀).add ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).hasFDerivAt.smul_const _)
  rw [h.fderiv]
  simp [area, crossVec]
  have h2 : 0 < ‖u‖ ^ 2 := by positivity
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  nlinarith

/-- A blended correction term along the axis: it vanishes on the axis, is smooth there and changes
the area spanned with the velocity by a convex share. -/
theorem blend_term {χ : Plane → ℝ} {G : Plane → Plane} {U : Set Plane} {p₀ u : Plane} {t : ℝ}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hχ : ContDiff ℝ ∞ χ)
    (hax : ∀ s, axisPoint s ∈ U → G (axisPoint s) = p₀ + s • u)
    (hdet : ∀ p ∈ U, 0 < LinearMap.det (fderiv ℝ G p).toLinearMap)
    (hcase : axisPoint t ∈ U ∨ ∀ᶠ p in 𝓝 (axisPoint t), χ p = 0) :
    ContDiffAt ℝ ∞ (fun p => χ p • (G p - middleStrip p₀ u p)) (axisPoint t) ∧
      χ (axisPoint t) • (G (axisPoint t) - middleStrip p₀ u (axisPoint t)) = 0 ∧
      ∃ d, (χ (axisPoint t) = 0 ∨ 0 < d) ∧
        area u (fderiv ℝ (fun p => χ p • (G p - middleStrip p₀ u p)) (axisPoint t) crossVec) =
          χ (axisPoint t) *
            (d - area u (fderiv ℝ (middleStrip p₀ u) (axisPoint t) crossVec)) := by
  rcases hcase with hmem | hzero
  · have hGc : ContDiffAt ℝ ∞ G (axisPoint t) := hG.contDiffAt (hU.mem_nhds hmem)
    have hm := (contDiff_middleStrip p₀ u).contDiffAt (x := axisPoint t)
    have hval : G (axisPoint t) - middleStrip p₀ u (axisPoint t) = 0 := by
      rw [hax t hmem]; simp [middleStrip]
    refine ⟨hχ.contDiffAt.smul (hGc.sub hm), by rw [hval, smul_zero],
      area u (fderiv ℝ G (axisPoint t) crossVec), Or.inr ?_, ?_⟩
    · have h := hdet _ hmem
      rw [det_fderiv_eq_area, fderiv_axisVec (hGc.differentiableAt (by simp))
        (eventually_of_mem ((hU.preimage continuous_axisPoint).mem_nhds hmem) hax)] at h
      exact h
    · have hd : HasFDerivAt (fun p => χ p • (G p - middleStrip p₀ u p)) _ (axisPoint t) :=
        (hχ.contDiffAt.differentiableAt (x := axisPoint t) (by simp)).hasFDerivAt.smul
          ((hGc.differentiableAt (by simp)).hasFDerivAt.sub
            (hm.differentiableAt (by simp)).hasFDerivAt)
      rw [hd.fderiv, hval]
      simp [area]
      ring
  · have hev : (fun p => χ p • (G p - middleStrip p₀ u p)) =ᶠ[𝓝 (axisPoint t)] fun _ => 0 :=
      hzero.mono fun p hp => by simp [hp]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, by rw [hzero.self_of_nhds, zero_smul],
      0, Or.inl hzero.self_of_nhds, ?_⟩
    rw [hev.fderiv_eq, hzero.self_of_nhds]
    simp [area]

/-- The cutoff that is one for parameters up to `1 / 2` and zero from `3 / 4` on. -/
def startCutoff (t : ℝ) : ℝ := Real.smoothTransition ((3 / 4 - t) * 4)

theorem startCutoff_of_le {t : ℝ} (h : t ≤ 1 / 2) : startCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem startCutoff_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : startCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Two strips at the ends of a straight axis extend to one along the axis. -/
theorem exists_strip {p₀ u : Plane} (hu : u ≠ 0) {L : ℝ} (hL : 3 ≤ L) {G₀ G₁ : Plane → Plane}
    {U₀ U₁ : Set Plane} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (h₀ : ∀ t ∈ Icc (-(1 / 2) : ℝ) 1, axisPoint t ∈ U₀)
    (h₁ : ∀ t ∈ Icc (L - 1) (L + 1 / 2), axisPoint t ∈ U₁)
    (hG₀ : ContDiffOn ℝ ∞ G₀ U₀) (hG₁ : ContDiffOn ℝ ∞ G₁ U₁)
    (hax₀ : ∀ t, axisPoint t ∈ U₀ → G₀ (axisPoint t) = p₀ + t • u)
    (hax₁ : ∀ t, axisPoint t ∈ U₁ → G₁ (axisPoint t) = p₀ + t • u)
    (hd₀ : ∀ p ∈ U₀, 0 < LinearMap.det (fderiv ℝ G₀ p).toLinearMap)
    (hd₁ : ∀ p ∈ U₁, 0 < LinearMap.det (fderiv ℝ G₁ p).toLinearMap) :
    ∃ (B : Plane → Plane) (V : Set Plane), IsOpen V ∧
      (∀ t ∈ Icc (-(1 / 2) : ℝ) (L + 1 / 2), axisPoint t ∈ V ∧ B (axisPoint t) = p₀ + t • u) ∧
      ContDiffOn ℝ ∞ B V ∧ InjOn B V ∧ (∀ p ∈ V, 0 < LinearMap.det (fderiv ℝ B p).toLinearMap) ∧
      (∀ p ∈ V, p 0 < 1 / 2 → p ∈ U₀ ∧ B p = G₀ p) ∧
      ∀ p ∈ V, L - 1 / 2 < p 0 → p ∈ U₁ ∧ B p = G₁ p := by
  set m := middleStrip p₀ u
  set χ₀ : Plane → ℝ := fun p => startCutoff (p 0)
  set χ₁ : Plane → ℝ := fun p => startCutoff (L - p 0)
  set T₀ : Plane → Plane := fun p => χ₀ p • (G₀ p - m p)
  set T₁ : Plane → Plane := fun p => χ₁ p • (G₁ p - m p)
  set B : Plane → Plane := fun p => m p + T₀ p + T₁ p with hB
  have hχ₀ : ContDiff ℝ ∞ χ₀ := by
    show ContDiff ℝ ∞ fun p : Plane => Real.smoothTransition ((3 / 4 - p 0) * 4)
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ₁ : ContDiff ℝ ∞ χ₁ := by
    show ContDiff ℝ ∞ fun p : Plane => Real.smoothTransition ((3 / 4 - (L - p 0)) * 4)
    exact Real.smoothTransition.contDiff.comp (by fun_prop)
  -- the open set of points near which both blended terms make sense
  set W : Set Plane := (U₀ ∪ {p | 3 / 4 < p 0}) ∩ (U₁ ∪ {p | p 0 < L - 3 / 4}) with hW
  have hlt : ∀ a : ℝ, IsOpen {p : Plane | a < p 0} ∧ IsOpen {p : Plane | p 0 < a} := fun a =>
    ⟨isOpen_lt continuous_const (by fun_prop), isOpen_lt (by fun_prop) continuous_const⟩
  have hWo : IsOpen W := (hU₀.union (hlt _).1).inter (hU₁.union (hlt _).2)
  have hz₀ : ∀ p : Plane, 3 / 4 < p 0 → ∀ᶠ q in 𝓝 p, χ₀ q = 0 := fun p hp =>
    eventually_of_mem ((hlt _).1.mem_nhds hp) fun q hq => startCutoff_of_ge (le_of_lt hq)
  have hz₁ : ∀ p : Plane, p 0 < L - 3 / 4 → ∀ᶠ q in 𝓝 p, χ₁ q = 0 := fun p hp =>
    eventually_of_mem ((hlt _).2.mem_nhds hp)
      fun q (hq : q 0 < L - 3 / 4) => startCutoff_of_ge (by linarith)
  have haxW : ∀ t ∈ Icc (-(1 / 2) : ℝ) (L + 1 / 2), axisPoint t ∈ W := fun t ht =>
    ⟨if h : t ≤ 1 then Or.inl (h₀ t ⟨ht.1, h⟩) else Or.inr (by simp [axisPoint]; linarith),
      if h : L - 1 ≤ t then Or.inl (h₁ t ⟨h, ht.2⟩) else Or.inr (by simp [axisPoint]; linarith)⟩
  have hBW : ContDiffOn ℝ ∞ B W := fun p hp => by
    refine ContDiffAt.contDiffWithinAt (((contDiff_middleStrip p₀ u).contDiffAt.add ?_).add ?_)
    · rcases hp.1 with h | h
      · exact hχ₀.contDiffAt.smul ((hG₀.contDiffAt (hU₀.mem_nhds h)).sub
          (contDiff_middleStrip p₀ u).contDiffAt)
      · exact contDiffAt_const.congr_of_eventuallyEq
          ((hz₀ p h).mono fun q hq => show T₀ q = 0 by simp [T₀, hq])
    · rcases hp.2 with h | h
      · exact hχ₁.contDiffAt.smul ((hG₁.contDiffAt (hU₁.mem_nhds h)).sub
          (contDiff_middleStrip p₀ u).contDiffAt)
      · exact contDiffAt_const.congr_of_eventuallyEq
          ((hz₁ p h).mono fun q hq => show T₁ q = 0 by simp [T₁, hq])
  have haxis : ∀ t, axisPoint t ∈ W →
      B (axisPoint t) = p₀ + t • u ∧
        area u (fderiv ℝ B (axisPoint t) crossVec) > 0 := by
    intro t ht
    obtain ⟨hc₀, hv₀, d₀, hd₀', ha₀⟩ := blend_term (t := t) hU₀ hG₀ hχ₀ hax₀ hd₀
      (ht.1.imp id fun h => hz₀ _ h)
    obtain ⟨hc₁, hv₁, d₁, hd₁', ha₁⟩ := blend_term (t := t) hU₁ hG₁ hχ₁ hax₁ hd₁
      (ht.2.imp id fun h => hz₁ _ h)
    refine ⟨?_, ?_⟩
    · show m (axisPoint t) + T₀ (axisPoint t) + T₁ (axisPoint t) = _
      rw [show T₀ (axisPoint t) = 0 from hv₀, show T₁ (axisPoint t) = 0 from hv₁]
      simp [m, middleStrip, axisPoint]
    · have hD : fderiv ℝ B (axisPoint t) = fderiv ℝ m (axisPoint t) + fderiv ℝ T₀ (axisPoint t) +
          fderiv ℝ T₁ (axisPoint t) :=
        ((((contDiff_middleStrip p₀ u).contDiffAt.differentiableAt (by simp)).hasFDerivAt.add
          (hc₀.differentiableAt (by simp)).hasFDerivAt).add
          (hc₁.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hlin : ∀ a b c : Plane, area u (a + b + c) = area u a + area u b + area u c := by
        intro a b c; simp [area]; ring
      rw [hD, add_apply, add_apply, hlin,
        show area u (fderiv ℝ T₀ (axisPoint t) crossVec) = _ from ha₀,
        show area u (fderiv ℝ T₁ (axisPoint t) crossVec) = _ from ha₁]
      have hm := area_fderiv_middleStrip (p₀ := p₀) hu t
      set A := area u (fderiv ℝ m (axisPoint t) crossVec)
      have hA : 0 < A := hm
      have b₀ : χ₀ (axisPoint t) ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have b₁ : χ₁ (axisPoint t) ∈ Icc (0 : ℝ) 1 :=
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      rcases le_or_gt (3 / 4) t with h | h
      · have e₀ : χ₀ (axisPoint t) = 0 := startCutoff_of_ge (by simpa [axisPoint] using h)
        rw [e₀]
        rcases eq_or_lt_of_le b₁.1 with e₁ | e₁
        · rw [← e₁]; linarith
        · have hd : 0 < d₁ := hd₁'.resolve_left e₁.ne'
          nlinarith [b₁.2, mul_pos e₁ hd, mul_nonneg (sub_nonneg.2 b₁.2) hA.le]
      · have e₁ : χ₁ (axisPoint t) = 0 := startCutoff_of_ge (by simp; linarith)
        rw [e₁]
        rcases eq_or_lt_of_le b₀.1 with e₀ | e₀
        · rw [← e₀]; linarith
        · have hd : 0 < d₀ := hd₀'.resolve_left e₀.ne'
          nlinarith [b₀.2, mul_pos e₀ hd, mul_nonneg (sub_nonneg.2 b₀.2) hA.le]
  have hdet : ∀ t ∈ Icc (-(1 / 2) : ℝ) (L + 1 / 2),
      0 < LinearMap.det (fderiv ℝ B (axisPoint t)).toLinearMap := fun t ht => by
    have hev : ∀ᶠ s in 𝓝 t, B (axisPoint s) = p₀ + s • u :=
      eventually_of_mem ((hWo.preimage continuous_axisPoint).mem_nhds (haxW t ht))
        fun s hs => (haxis s hs).1
    rw [det_fderiv_eq_area,
      fderiv_axisVec ((hBW.contDiffAt (hWo.mem_nhds (haxW t ht))).differentiableAt (by simp)) hev]
    exact (haxis t (haxW t ht)).2
  -- injective near the axis
  set K := axisPoint '' Icc (-(1 / 2) : ℝ) (L + 1 / 2) with hK
  have hKW : K ⊆ W := image_subset_iff.2 haxW
  have hinjK : InjOn B K := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
    rw [(haxis s (haxW s hs)).1, (haxis t (haxW t ht)).1, add_right_inj] at h
    rw [smul_left_injective ℝ hu h]
  have hloc : ∀ p ∈ K, ∃ O ∈ 𝓝 p, InjOn B O := by
    rintro _ ⟨t, ht, rfl⟩
    have hcd := hBW.contDiffAt (hWo.mem_nhds (haxW t ht))
    have hs := hcd.hasStrictFDerivAt (n := ∞) (by simp)
    let A : Plane ≃L[ℝ] Plane := (LinearMap.equivOfDetNeZero
      (fderiv ℝ B (axisPoint t)).toLinearMap (hdet t ht).ne').toContinuousLinearEquiv
    have hA : HasStrictFDerivAt B (A : Plane →L[ℝ] Plane) (axisPoint t) := hs
    exact ⟨_, hA.eventually_left_inverse, fun a ha b hb h => by rw [← ha, ← hb, h]⟩
  obtain ⟨O, hO, hinjO⟩ := hinjK.exists_mem_nhdsSet (isCompact_Icc.image continuous_axisPoint)
    (fun p hp => (hBW.contDiffAt (hWo.mem_nhds (hKW hp))).continuousAt) hloc
  obtain ⟨O', hO'o, hKO', hO'O⟩ := mem_nhdsSet_iff_exists.1 hO
  set P : Set Plane := W ∩ (fun p => LinearMap.det (fderiv ℝ B p).toLinearMap) ⁻¹' Ioi 0
  have hP : IsOpen P := by
    refine ContinuousOn.isOpen_inter_preimage ?_ hWo isOpen_Ioi
    simp only [det_fderiv_eq_area, area]
    have hc := hBW.continuousOn_fderiv_of_isOpen hWo (by simp)
    fun_prop
  refine ⟨B, O' ∩ P ∩ (U₀ ∪ {p | 1 / 2 < p 0}) ∩ (U₁ ∪ {p | p 0 < L - 1 / 2}),
    ((hO'o.inter hP).inter (hU₀.union (hlt _).1)).inter (hU₁.union (hlt _).2),
    fun t ht => ⟨⟨⟨⟨hKO' ⟨t, ht, rfl⟩, haxW t ht, hdet t ht⟩, ?_⟩, ?_⟩, (haxis t (haxW t ht)).1⟩,
    hBW.mono fun p hp => hp.1.1.2.1, hinjO.mono fun p hp => hO'O hp.1.1.1,
    fun p hp => hp.1.1.2.2, fun p hp hp0 => ?_, fun p hp hp0 => ?_⟩
  · exact if h : t ≤ 1 then Or.inl (h₀ t ⟨ht.1, h⟩) else Or.inr (by simp [axisPoint]; linarith)
  · exact if h : L - 1 ≤ t then Or.inl (h₁ t ⟨h, ht.2⟩) else Or.inr (by simp [axisPoint]; linarith)
  · have e₀ : χ₀ p = 1 := startCutoff_of_le hp0.le
    have e₁ : χ₁ p = 0 := startCutoff_of_ge (by linarith)
    refine ⟨hp.1.2.resolve_right (fun h => lt_asymm h hp0), ?_⟩
    simp [hB, T₀, T₁, e₀, e₁]
  · have e₁ : χ₁ p = 1 := startCutoff_of_le (by linarith)
    have e₀ : χ₀ p = 0 := startCutoff_of_ge (by linarith)
    refine ⟨hp.2.resolve_right (fun h => lt_asymm h hp0), ?_⟩
    simp [hB, T₀, T₁, e₀, e₁]

end Canon.Skein.BandModel
