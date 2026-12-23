import Canon.Lemmas.Skein.PlaneArch
import Canon.Skein.HomotopicMulticurves
import Canon.Lemmas.Manifold.IccCurve
import Canon.Skein.MarkedSurfaceCurve
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for `Skein.HomotopicMulticurves`

* Curves: a constant map is not a curve; when every point is marked there is no curve, and
  when no point is marked there is no arc; a curve is a compact subset of the surface.
* Homotopy of curves is an equivalence relation; a curve is homotopic to itself run backwards
  and to each of its reparametrisations; homotopic curves are both arcs or both loops, and
  homotopic arcs have the same pair of end points.
* When the marked points form a finite set, the end points of a smooth family of curves cannot
  move, so that the condition on the end points of a homotopy holds by itself.
* Homotopy of multicurves is the relation `Multiset.Rel` of Mathlib for the homotopy of curves;
  it is an equivalence relation, compatible with sums, it preserves the number of curves, and
  for two single curves it is the homotopy of curves.
* Examples in the plane. With the integer points of the first axis marked, the graphs over
  `[n, n + 1]` of the smooth functions which vanish at `0` and `1` are arcs, any two of them are
  homotopic, and arcs over different intervals are not; two arcs over `[0, 1]` and `[1, 2]`
  form a multicurve homotopic to any other such pair in the other order, and not to an arc
  taken twice. With all the points of the axis marked, a curve cannot be pushed across the
  axis: the arch above the axis and the arch below, between the same two points, are not
  homotopic. With the origin marked, the circles around it are homotopic loops. A loop is not
  homotopic to an arc.
* Link: in a marked surface the curves on the interval `[0, 1]` in the sense of
  `Skein.MarkedSurface.IsCurve` are the restrictions of the arcs.
-/

namespace Skein.HomotopicMulticurvesSanity

open HomotopicMulticurves Set unitInterval
open scoped Manifold ContDiff Topology

noncomputable section

section Curves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold 𝓜 ∞ S] {M : Set S}

/-- The map `t ↦ 1 - t` preserves the set of parameters of a curve. -/
theorem mapsTo_one_sub_domain (b : Bool) :
    MapsTo (fun t : ℝ => 1 - t) (MarkedCurve.domain b) (MarkedCurve.domain b) := by
  cases b
  · intro t ht
    simp only [MarkedCurve.domain, Bool.false_eq_true, if_false, mem_Icc] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  · intro t _
    simp [MarkedCurve.domain]

/-- The set of parameters of a curve has unique derivatives. -/
theorem uniqueDiffOn_domain (b : Bool) : UniqueDiffOn ℝ (MarkedCurve.domain b) := by
  cases b
  · simp only [MarkedCurve.domain, Bool.false_eq_true, if_false]
    exact uniqueDiffOn_Icc (zero_lt_one' ℝ)
  · simp only [MarkedCurve.domain, if_true]
    exact uniqueDiffOn_univ

/-- The curve with a given parametrisation. -/
def mkCurve (loop : Bool) (toFun : ℝ → S) (periodic : loop = true → Function.Periodic toFun 1)
    (eq_projIcc : loop = false → ∀ t, toFun t = toFun (projIcc 0 1 zero_le_one t))
    (contMDiffOn : ContMDiffOn 𝓘(ℝ) 𝓜 ∞ toFun (MarkedCurve.domain loop))
    (mfderivWithin_ne_zero : ∀ t ∈ MarkedCurve.domain loop,
      mfderivWithin 𝓘(ℝ) 𝓜 toFun (MarkedCurve.domain loop) t ≠ 0)
    (mem_marked : loop = false → toFun 0 ∈ M ∧ toFun 1 ∈ M)
    (notMem_marked : ∀ t, (loop = true ∨ t ∈ Ioo 0 1) → toFun t ∉ M) : MarkedCurve 𝓜 S M :=
  ⟨(loop, toFun), periodic, eq_projIcc, contMDiffOn, mfderivWithin_ne_zero, mem_marked,
    notMem_marked⟩

/-- The parametrisation of a loop has period `1`. -/
theorem curve_periodic (c : MarkedCurve 𝓜 S M) (h : c.loop = true) :
    Function.Periodic c.toFun 1 :=
  c.2.1 h

/-- Outside `[0, 1]` the parametrisation of an arc takes the value at the nearest end point. -/
theorem curve_eq_projIcc (c : MarkedCurve 𝓜 S M) (h : c.loop = false) (t : ℝ) :
    c.toFun t = c.toFun (projIcc 0 1 zero_le_one t) :=
  c.2.2.1 h t

/-- The parametrisation of a curve is smooth. -/
theorem curve_contMDiffOn (c : MarkedCurve 𝓜 S M) :
    ContMDiffOn 𝓘(ℝ) 𝓜 ∞ c.toFun (MarkedCurve.domain c.loop) :=
  c.2.2.2.1

/-- A curve is immersed: its velocity is nowhere zero. -/
theorem curve_mfderivWithin_ne_zero (c : MarkedCurve 𝓜 S M) (t : ℝ)
    (ht : t ∈ MarkedCurve.domain c.loop) :
    mfderivWithin 𝓘(ℝ) 𝓜 c.toFun (MarkedCurve.domain c.loop) t ≠ 0 :=
  c.2.2.2.2.1 t ht

/-- The two end points of an arc are marked points. -/
theorem curve_mem_marked (c : MarkedCurve 𝓜 S M) (h : c.loop = false) :
    c.toFun 0 ∈ M ∧ c.toFun 1 ∈ M :=
  c.2.2.2.2.2.1 h

/-- No point of a loop and no interior point of an arc is a marked point. -/
theorem curve_notMem_marked (c : MarkedCurve 𝓜 S M) (t : ℝ)
    (ht : c.loop = true ∨ t ∈ Ioo (0 : ℝ) 1) : c.toFun t ∉ M :=
  c.2.2.2.2.2.2 t ht

/-- A curve is determined by its parametrisation: an arc is not a loop. -/
theorem curve_eq_of_toFun_eq {c d : MarkedCurve 𝓜 S M} (h : c.toFun = d.toFun) : c = d := by
  have hcl : c.loop = d.loop := by
    cases hc : c.loop <;> cases hd : d.loop
    · rfl
    · have hm := ((curve_mem_marked c) hc).1
      rw [h] at hm
      exact absurd hm ((curve_notMem_marked d) 0 (Or.inl hd))
    · have hm := ((curve_mem_marked d) hd).1
      rw [← h] at hm
      exact absurd hm ((curve_notMem_marked c) 0 (Or.inl hc))
    · rfl
  exact Subtype.ext (Prod.ext hcl h)

/-- **Non-example: a constant map is not a curve**, because a curve is immersed. -/
theorem not_isMarkedCurve_const (p : S) (loop : Bool) :
    ¬ IsMarkedCurve 𝓜 M loop fun _ => p := fun h =>
  h.2.2.2.1 0 (by cases loop <;> simp [MarkedCurve.domain]) mfderivWithin_const

/-- **Non-example: when every point is marked there is no curve**: a loop meets no marked
point, and an arc meets the marked points at its two end points only. -/
theorem not_isMarkedCurve_univ (loop : Bool) (x : ℝ → S) :
    ¬ IsMarkedCurve 𝓜 (univ : Set S) loop x := fun h =>
  h.2.2.2.2.2 (1 / 2) (Or.inr ⟨by norm_num, by norm_num⟩) (mem_univ _)

/-- **Non-example: when no point is marked there is no arc**: the end points of an arc are
marked points. -/
theorem not_isMarkedCurve_empty (x : ℝ → S) : ¬ IsMarkedCurve 𝓜 (∅ : Set S) false x := fun h =>
  (h.2.2.2.2.1 rfl).1

/-- **A curve is a compact subset of the surface**: the image of an interval or of a circle.
The parametrisation of a curve takes all its values on `[0, 1]`. -/
theorem isCompact_range_toFun (c : MarkedCurve 𝓜 S M) : IsCompact (range c.toFun) := by
  have hsub : Icc (0 : ℝ) 1 ⊆ MarkedCurve.domain c.loop := by
    cases c.loop <;> simp [MarkedCurve.domain]
  have himg : range c.toFun = c.toFun '' Icc 0 1 := by
    cases hc : c.loop
    · refine (image_subset_range _ _).antisymm' ?_
      rintro _ ⟨t, rfl⟩
      rw [curve_eq_projIcc c hc t]
      exact mem_image_of_mem _ (projIcc 0 1 zero_le_one t).2
    · have h := (curve_periodic c hc).image_Icc zero_lt_one 0
      rw [zero_add] at h
      exact h.symm
  rw [himg]
  exact isCompact_Icc.image_of_continuousOn ((curve_contMDiffOn c).continuousOn.mono hsub)

/-- A curve run backwards. -/
def reverse (c : MarkedCurve 𝓜 S M) : MarkedCurve 𝓜 S M :=
  mkCurve (loop := c.loop)
    (toFun := fun t => c.toFun (1 - t))
    (periodic := fun h t => by
      show c.toFun (1 - (t + 1)) = c.toFun (1 - t)
      have e := (curve_periodic c) h (1 - (t + 1))
      rw [show 1 - (t + 1) + 1 = 1 - t by ring] at e
      exact e.symm)
    (eq_projIcc := fun h t => by
      show c.toFun (1 - t) = c.toFun (1 - (projIcc 0 1 zero_le_one t : ℝ))
      rw [(curve_eq_projIcc c) h (1 - t),
        (curve_eq_projIcc c) h (1 - (projIcc 0 1 zero_le_one t : ℝ))]
      congr 1
      rcases le_total t 0 with h0 | h0
      · rw [projIcc_of_le_left _ h0, projIcc_of_right_le _ (by linarith : (1 : ℝ) ≤ 1 - t)]
        simp
      rcases le_total t 1 with h1 | h1
      · rw [projIcc_of_mem _ ⟨h0, h1⟩]
      · rw [projIcc_of_right_le _ h1, projIcc_of_le_left _ (by linarith : 1 - t ≤ 0)]
        simp)
    (contMDiffOn := by
      have hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => 1 - t) :=
        (contDiff_const.sub contDiff_id).contMDiff
      exact (curve_contMDiffOn c).comp hg.contMDiffOn (mapsTo_one_sub_domain c.loop))
    (mfderivWithin_ne_zero := fun t ht h0 => by
      have hD := mapsTo_one_sub_domain c.loop
      have hu : UniqueDiffWithinAt ℝ (MarkedCurve.domain c.loop) t :=
        uniqueDiffOn_domain c.loop t ht
      have hcd : MDifferentiableWithinAt 𝓘(ℝ) 𝓜 c.toFun (MarkedCurve.domain c.loop) (1 - t) :=
        ((curve_contMDiffOn c) _ (hD ht)).mdifferentiableWithinAt (by simp)
      have hgd : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => 1 - x)
          (MarkedCurve.domain c.loop) t :=
        mdifferentiableWithinAt_iff_differentiableWithinAt.2
          (differentiableAt_id.const_sub 1).differentiableWithinAt
      have key := mfderivWithin_comp t hcd hgd (fun x hx => hD hx)
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
      have hf : HasFDerivAt (fun x : ℝ => 1 - x) (-ContinuousLinearMap.id ℝ ℝ) t :=
        (hasFDerivAt_id t).const_sub 1
      have hder : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun x : ℝ => 1 - x) (MarkedCurve.domain c.loop) t =
          -ContinuousLinearMap.id ℝ ℝ :=
        hf.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin
          (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
      rw [hder] at key
      have e : mfderivWithin 𝓘(ℝ) 𝓜 (c.toFun ∘ fun x : ℝ => 1 - x) (MarkedCurve.domain c.loop) t
          (1 : ℝ) = mfderivWithin 𝓘(ℝ) 𝓜 c.toFun (MarkedCurve.domain c.loop) (1 - t) (-1 : ℝ) := by
        rw [key]
        rfl
      have e2 : mfderivWithin 𝓘(ℝ) 𝓜 (c.toFun ∘ fun x : ℝ => 1 - x) (MarkedCurve.domain c.loop) t =
          0 := h0
      rw [e2] at e
      have e3 : mfderivWithin 𝓘(ℝ) 𝓜 c.toFun (MarkedCurve.domain c.loop) (1 - t) (-1 : ℝ) =
          -mfderivWithin 𝓘(ℝ) 𝓜 c.toFun (MarkedCurve.domain c.loop) (1 - t) (1 : ℝ) :=
        map_neg _ _
      have e4 : mfderivWithin 𝓘(ℝ) 𝓜 c.toFun (MarkedCurve.domain c.loop) (1 - t) (-1 : ℝ) = 0 :=
        e.symm.trans rfl
      apply (curve_mfderivWithin_ne_zero c) (1 - t) (hD ht)
      refine ContinuousLinearMap.ext_ring ?_
      exact (neg_eq_zero.mp (e3.symm.trans e4)).trans rfl)
    (mem_marked := fun h => by
      refine ⟨?_, ?_⟩
      · show c.toFun (1 - 0) ∈ M
        rw [sub_zero]
        exact ((curve_mem_marked c) h).2
      · show c.toFun (1 - 1) ∈ M
        rw [sub_self]
        exact ((curve_mem_marked c) h).1)
    (notMem_marked := fun t ht =>
      (curve_notMem_marked c) (1 - t) (ht.imp id fun h => ⟨by linarith [h.2], by linarith [h.1]⟩))

/-- Running a curve backwards twice gives the curve back. -/
theorem reverse_reverse (c : MarkedCurve 𝓜 S M) : reverse (reverse c) = c :=
  curve_eq_of_toFun_eq (funext fun t => by
    show c.toFun (1 - (1 - t)) = c.toFun t
    rw [sub_sub_cancel])

/-- The constant family at a curve is a homotopy of curves. -/
theorem isRegularHomotopy_const (c : MarkedCurve 𝓜 S M) :
    MarkedCurve.IsRegularHomotopy fun _ : I => c :=
  ⟨fun _ => rfl, (curve_contMDiffOn c).comp
    (contDiff_snd.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ)).contMDiffOn
    fun _ hp => hp.2, fun _ _ => ⟨rfl, rfl⟩⟩

/-- A homotopy of curves run backwards in time is a homotopy of curves. -/
theorem isRegularHomotopy_symm {F : I → MarkedCurve 𝓜 S M}
    (hF : MarkedCurve.IsRegularHomotopy F) : MarkedCurve.IsRegularHomotopy fun s => F (σ s) := by
  refine ⟨fun s => (hF.1 _).trans (hF.1 _).symm, ?_, fun h s => ?_⟩
  · have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (1 - p.1, p.2)) :=
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contMDiff
    have hcl : (F (σ 0)).loop = (F 0).loop := hF.1 _
    dsimp only
    rw [hcl]
    refine (hF.2.1.comp hg.contMDiffOn ?_).congr ?_
    · rintro ⟨s, t⟩ ⟨hs, ht⟩
      exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ht⟩
    · rintro ⟨s, t⟩ ⟨hs, -⟩
      have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have e : σ (projIcc 0 1 zero_le_one s) = projIcc 0 1 zero_le_one (1 - s) := by
        ext
        rw [coe_symm_eq, projIcc_of_mem _ hs, projIcc_of_mem _ hs']
      simp only [Function.comp_apply, e]
  · have h0 : (F 0).loop = false := (hF.1 (σ 0)).symm.trans h
    have e1 := hF.2.2 h0 (σ s)
    have e2 := hF.2.2 h0 (σ 0)
    exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩

/-- Running backwards every curve of a homotopy of curves gives a homotopy of curves. -/
theorem isRegularHomotopy_reverse {F : I → MarkedCurve 𝓜 S M}
    (hF : MarkedCurve.IsRegularHomotopy F) :
    MarkedCurve.IsRegularHomotopy fun s => reverse (F s) := by
  refine ⟨fun s => hF.1 s, ?_, fun h s => ?_⟩
  · have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => (p.1, 1 - p.2)) :=
      (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff
    exact hF.2.1.comp hg.contMDiffOn fun p hp => ⟨hp.1, mapsTo_one_sub_domain _ hp.2⟩
  · have e := hF.2.2 h s
    refine ⟨?_, ?_⟩
    · show (F s).toFun (1 - 0) = (F 0).toFun (1 - 0)
      rw [sub_zero]
      exact e.2
    · show (F s).toFun (1 - 1) = (F 0).toFun (1 - 1)
      rw [sub_self]
      exact e.1

/-- Two curves are homotopic exactly when a homotopy of curves leads from the first to the
second or to the second run backwards. -/
theorem homotopic_iff {c d : MarkedCurve 𝓜 S M} : c.Homotopic d ↔ ∃ F : I → MarkedCurve 𝓜 S M,
    MarkedCurve.IsRegularHomotopy F ∧ F 0 = c ∧ (F 1 = d ∨ F 1 = reverse d) := by
  constructor
  · rintro ⟨F, hF, h0, h1 | h1⟩
    · exact ⟨F, hF, h0, Or.inl (curve_eq_of_toFun_eq h1)⟩
    · exact ⟨F, hF, h0, Or.inr (curve_eq_of_toFun_eq (d := reverse d) h1)⟩
  · rintro ⟨F, hF, h0, h1 | h1⟩
    · exact ⟨F, hF, h0, Or.inl (by rw [h1])⟩
    · exact ⟨F, hF, h0, Or.inr (by rw [h1]; rfl)⟩

/-- Two homotopies of curves one after the other, each slowed down near its two ends. -/
def concatFamily (F₁ F₂ : I → MarkedCurve 𝓜 S M) (s : I) : MarkedCurve 𝓜 S M :=
  if (s : ℝ) ≤ 1 / 2 then F₁ (projIcc 0 1 zero_le_one (Real.smoothTransition (4 * s)))
  else F₂ (projIcc 0 1 zero_le_one (Real.smoothTransition (4 * s - 3)))

/-- The two homotopies one after the other start where the first starts. -/
theorem concatFamily_zero (F₁ F₂ : I → MarkedCurve 𝓜 S M) : concatFamily F₁ F₂ 0 = F₁ 0 := by
  have e : projIcc (0 : ℝ) 1 zero_le_one (Real.smoothTransition (4 * ((0 : I) : ℝ))) = 0 := by
    rw [Set.Icc.coe_zero, mul_zero, Real.smoothTransition.zero_of_nonpos le_rfl]
    exact projIcc_left zero_le_one
  rw [concatFamily, if_pos (by norm_num), e]

/-- The two homotopies one after the other end where the second ends. -/
theorem concatFamily_one (F₁ F₂ : I → MarkedCurve 𝓜 S M) : concatFamily F₁ F₂ 1 = F₂ 1 := by
  have e : projIcc (0 : ℝ) 1 zero_le_one (Real.smoothTransition (4 * ((1 : I) : ℝ) - 3)) =
      1 := by
    rw [Set.Icc.coe_one, Real.smoothTransition.one_of_one_le (by norm_num)]
    exact projIcc_right zero_le_one
  rw [concatFamily, if_neg (by norm_num), e]

/-- The curves of two homotopies one after the other are all arcs or all loops. -/
theorem concatFamily_loop {F₁ F₂ : I → MarkedCurve 𝓜 S M}
    (h₁ : MarkedCurve.IsRegularHomotopy F₁) (h₂ : MarkedCurve.IsRegularHomotopy F₂)
    (h : F₁ 1 = F₂ 0) (s : I) : (concatFamily F₁ F₂ s).loop = (F₁ 0).loop := by
  unfold concatFamily
  split_ifs
  · exact h₁.1 _
  · rw [h₂.1, ← h, h₁.1]

/-- Two homotopies of curves, the second starting where the first ends, give one after the other
a homotopy of curves. -/
theorem isRegularHomotopy_concatFamily {F₁ F₂ : I → MarkedCurve 𝓜 S M}
    (h₁ : MarkedCurve.IsRegularHomotopy F₁) (h₂ : MarkedCurve.IsRegularHomotopy F₂)
    (h : F₁ 1 = F₂ 0) : MarkedCurve.IsRegularHomotopy (concatFamily F₁ F₂) := by
  refine ⟨fun s => (concatFamily_loop h₁ h₂ h s).trans (concatFamily_loop h₁ h₂ h 0).symm,
    ?_, ?_⟩
  · rw [concatFamily_zero]
    have hD2 : MarkedCurve.domain (F₂ 0).loop = MarkedCurve.domain (F₁ 0).loop := by
      rw [← h, h₁.1]
    have hτ : ∀ x : ℝ, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
      ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
    have hg₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : ℝ × ℝ => (Real.smoothTransition (4 * p.1), p.2)) :=
      ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
        contDiff_snd).contMDiff
    have hg₂ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun p : ℝ × ℝ => (Real.smoothTransition (4 * p.1 - 3), p.2)) :=
      ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd).contMDiff
    have hF₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓜 ∞
        (fun p : ℝ × ℝ =>
          (F₁ (projIcc 0 1 zero_le_one (Real.smoothTransition (4 * p.1)))).toFun p.2)
        (Icc 0 1 ×ˢ MarkedCurve.domain (F₁ 0).loop) :=
      h₁.2.1.comp hg₁.contMDiffOn fun p hp => ⟨hτ _, hp.2⟩
    have hF₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓜 ∞
        (fun p : ℝ × ℝ =>
          (F₂ (projIcc 0 1 zero_le_one (Real.smoothTransition (4 * p.1 - 3)))).toFun p.2)
        (Icc 0 1 ×ˢ MarkedCurve.domain (F₁ 0).loop) :=
      h₂.2.1.comp hg₂.contMDiffOn fun p hp => ⟨hτ _, by rw [hD2]; exact hp.2⟩
    have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := projIcc_left zero_le_one
    have e1 : projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : I) := projIcc_right zero_le_one
    have eq₁ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ MarkedCurve.domain (F₁ 0).loop, p.1 < 3 / 4 →
        (concatFamily F₁ F₂ (projIcc 0 1 zero_le_one p.1)).toFun p.2 =
          (F₁ (projIcc 0 1 zero_le_one (Real.smoothTransition (4 * p.1)))).toFun p.2 := by
      rintro ⟨s, t⟩ ⟨hs, -⟩ hlt
      simp only [concatFamily, projIcc_of_mem _ hs, Subtype.coe_mk] at hlt ⊢
      split_ifs with hle
      · rfl
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * s - 3 ≤ 0),
          Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 4 * s), e0, e1, h]
    have eq₂ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ MarkedCurve.domain (F₁ 0).loop, 1 / 4 < p.1 →
        (concatFamily F₁ F₂ (projIcc 0 1 zero_le_one p.1)).toFun p.2 =
          (F₂ (projIcc 0 1 zero_le_one (Real.smoothTransition (4 * p.1 - 3)))).toFun p.2 := by
      rintro ⟨s, t⟩ ⟨hs, -⟩ hlt
      simp only [concatFamily, projIcc_of_mem _ hs, Subtype.coe_mk] at hlt ⊢
      split_ifs with hle
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 4 * s - 3 ≤ 0),
          Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 4 * s), e0, e1, h]
      · rfl
    intro p hp
    rcases lt_or_ge p.1 (3 / 4) with hlt | hge
    · refine (hF₁ p hp).congr_of_eventuallyEq ?_ (eq₁ p hp hlt)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt)]
        with q hq hq'
      exact eq₁ q hq hq'
    · have hgt : (1 / 4 : ℝ) < p.1 := by linarith
      refine (hF₂ p hp).congr_of_eventuallyEq ?_ (eq₂ p hp hgt)
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds hgt)]
        with q hq hq'
      exact eq₂ q hq hq'
  · intro harc s
    rw [concatFamily_zero] at harc ⊢
    have harc₂ : (F₂ 0).loop = false := by rw [← h, h₁.1]; exact harc
    have e1 := h₁.2.2 harc 1
    rw [h] at e1
    unfold concatFamily
    split_ifs
    · exact h₁.2.2 harc _
    · have e2 := h₂.2.2 harc₂ (projIcc 0 1 zero_le_one (Real.smoothTransition (4 * (s : ℝ) - 3)))
      exact ⟨e2.1.trans e1.1, e2.2.trans e1.2⟩

/-- Homotopy of curves is reflexive. -/
theorem homotopic_refl (c : MarkedCurve 𝓜 S M) : c.Homotopic c :=
  ⟨fun _ => c, isRegularHomotopy_const c, rfl, Or.inl rfl⟩

/-- Homotopy of curves is symmetric. -/
theorem homotopic_symm {c d : MarkedCurve 𝓜 S M} (h : c.Homotopic d) : d.Homotopic c := by
  obtain ⟨F, hF, h0, h1 | h1⟩ := homotopic_iff.1 h
  · refine homotopic_iff.2 ⟨fun s => F (σ s), isRegularHomotopy_symm hF, ?_, Or.inl ?_⟩
    · simp only [symm_zero, h1]
    · simp only [symm_one, h0]
  · refine homotopic_iff.2 ⟨fun s => reverse (F (σ s)),
      isRegularHomotopy_reverse (isRegularHomotopy_symm hF), ?_, Or.inr ?_⟩
    · simp only [symm_zero, h1, reverse_reverse]
    · simp only [symm_one, h0]

/-- Homotopy of curves is transitive. -/
theorem homotopic_trans {c d e : MarkedCurve 𝓜 S M} (h₁ : c.Homotopic d)
    (h₂ : d.Homotopic e) : c.Homotopic e := by
  obtain ⟨F₁, hF₁, h₁0, h₁1⟩ := homotopic_iff.1 h₁
  obtain ⟨F₂, hF₂, h₂0, h₂1⟩ := homotopic_iff.1 h₂
  rcases h₁1 with h₁1 | h₁1
  · refine homotopic_iff.2 ⟨concatFamily F₁ F₂, isRegularHomotopy_concatFamily hF₁ hF₂
      (h₁1.trans h₂0.symm), by rw [concatFamily_zero, h₁0], ?_⟩
    rw [concatFamily_one]
    exact h₂1
  · refine homotopic_iff.2 ⟨concatFamily F₁ (fun s => reverse (F₂ s)),
      isRegularHomotopy_concatFamily hF₁ (isRegularHomotopy_reverse hF₂) ?_,
      by rw [concatFamily_zero, h₁0], ?_⟩
    · show F₁ 1 = reverse (F₂ 0)
      rw [h₁1, h₂0]
    · rw [concatFamily_one]
      show reverse (F₂ 1) = e ∨ reverse (F₂ 1) = reverse e
      rcases h₂1 with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (by rw [h, reverse_reverse])

/-- **Homotopy of curves is an equivalence relation.** -/
theorem homotopic_equivalence :
    Equivalence (MarkedCurve.Homotopic : MarkedCurve 𝓜 S M → MarkedCurve 𝓜 S M → Prop) :=
  ⟨homotopic_refl, homotopic_symm, homotopic_trans⟩

/-- **A curve is homotopic to itself run backwards**: homotopy classes have no orientation. -/
theorem homotopic_reverse (c : MarkedCurve 𝓜 S M) : c.Homotopic (reverse c) :=
  ⟨fun _ => c, isRegularHomotopy_const c, rfl, Or.inr (funext fun t => by
    show c.toFun t = c.toFun (1 - (1 - t))
    rw [sub_sub_cancel])⟩

/-- **Homotopy does not see the direction**: a curve is homotopic to every curve with the same
points taken in the other direction. -/
theorem homotopic_of_eq_reverse {c d : MarkedCurve 𝓜 S M}
    (h : ∀ t, d.toFun t = c.toFun (1 - t)) : c.Homotopic d :=
  ⟨fun _ => c, isRegularHomotopy_const c, rfl, Or.inr (funext fun t => by
    rw [h, sub_sub_cancel])⟩

/-- Homotopic curves are both arcs or both loops. -/
theorem loop_eq_of_homotopic {c d : MarkedCurve 𝓜 S M} (h : c.Homotopic d) :
    c.loop = d.loop := by
  obtain ⟨F, hF, h0, h1 | h1⟩ := homotopic_iff.1 h
  · rw [← h0, ← h1, hF.1 1]
  · rw [← h0, ← hF.1 1, h1]
    rfl

/-- **Homotopic arcs have the same end points**, up to their order. -/
theorem ends_eq_of_homotopic {c d : MarkedCurve 𝓜 S M} (h : c.Homotopic d)
    (hc : c.loop = false) :
    ({c.toFun 0, c.toFun 1} : Set S) = {d.toFun 0, d.toFun 1} := by
  obtain ⟨F, hF, h0, h1⟩ := homotopic_iff.1 h
  have e := hF.2.2 (by rw [h0]; exact hc) 1
  rw [h0] at e
  rcases h1 with h1 | h1
  · rw [h1] at e
    rw [e.1, e.2]
  · rw [h1] at e
    have e0 : d.toFun 1 = c.toFun 0 := by
      have h := e.1
      change d.toFun (1 - 0) = c.toFun 0 at h
      rwa [sub_zero] at h
    have e1 : d.toFun 0 = c.toFun 1 := by
      have h := e.2
      change d.toFun (1 - 1) = c.toFun 1 at h
      rwa [sub_self] at h
    rw [e0, e1, Set.pair_comm]

/-- **With finitely many marked points the end points cannot move**: a smooth family of curves,
all of them arcs, in a Hausdorff surface with a finite set of marked points is a homotopy of
curves. The condition that the end points stay fixed follows from the other ones. -/
theorem isRegularHomotopy_of_finite [T2Space S] (hM : M.Finite) {F : I → MarkedCurve 𝓜 S M}
    (hloop : ∀ s, (F s).loop = (F 0).loop)
    (hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓜 ∞
      (fun p : ℝ × ℝ => (F (projIcc 0 1 zero_le_one p.1)).toFun p.2)
      (Icc 0 1 ×ˢ MarkedCurve.domain (F 0).loop)) : MarkedCurve.IsRegularHomotopy F := by
  refine ⟨hloop, hsmooth, fun harc s => ?_⟩
  have hdom : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ MarkedCurve.domain (F 0).loop := fun t ht => by
    rw [harc]
    simpa [MarkedCurve.domain] using ht
  have key : ∀ t ∈ Icc (0 : ℝ) 1, (∀ u : I, (F u).toFun t ∈ M) →
      (F s).toFun t = (F 0).toFun t := by
    intro t ht hm
    have hc : ContinuousOn (fun r : ℝ => (F (projIcc 0 1 zero_le_one r)).toFun t) (Icc 0 1) :=
      hsmooth.continuousOn.comp
        (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => t)).continuousOn
        fun r hr => ⟨hr, hdom t ht⟩
    have hm' : MapsTo (fun r : ℝ => (F (projIcc 0 1 zero_le_one r)).toFun t) (Icc 0 1) M :=
      fun r _ => hm _
    have e := isPreconnected_Icc.constant_of_mapsTo hM.isDiscrete hc hm'
      s.2 (left_mem_Icc.2 zero_le_one)
    have es : projIcc (0 : ℝ) 1 zero_le_one s = s := projIcc_val zero_le_one s
    have e0 : projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) := projIcc_left zero_le_one
    simpa only [es, e0] using e
  have hmk : ∀ u : I, (F u).toFun 0 ∈ M ∧ (F u).toFun 1 ∈ M :=
    fun u => (curve_mem_marked (F u)) ((hloop u).trans harc)
  exact ⟨key 0 (left_mem_Icc.2 zero_le_one) fun u => (hmk u).1,
    key 1 (right_mem_Icc.2 zero_le_one) fun u => (hmk u).2⟩

/-- A strictly increasing map which fixes the two ends of `[0, 1]` preserves the set of
parameters of a curve. -/
theorem mapsTo_domain_of_strictMono (c : MarkedCurve 𝓜 S M) {g : ℝ → ℝ} (hm : StrictMono g)
    (harc : c.loop = false → g 0 = 0 ∧ g 1 = 1) :
    MapsTo g (MarkedCurve.domain c.loop) (MarkedCurve.domain c.loop) := by
  cases hc : c.loop
  · obtain ⟨h0, h1⟩ := harc hc
    intro t ht
    simp only [MarkedCurve.domain, Bool.false_eq_true, if_false, mem_Icc] at ht ⊢
    exact ⟨h0.symm.trans_le (hm.monotone ht.1), (hm.monotone ht.2).trans_eq h1⟩
  · intro t _
    simp [MarkedCurve.domain]

/-- A curve with another parametrisation: the composite with a smooth map `g` of the line with
positive derivative, which fixes `0` and `1` if the curve is an arc and commutes with the
translation by `1` if the curve is a loop. -/
def reparam (c : MarkedCurve 𝓜 S M) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ t, 0 < deriv g t) (harc : c.loop = false → g 0 = 0 ∧ g 1 = 1)
    (hloop : c.loop = true → ∀ t, g (t + 1) = g t + 1) : MarkedCurve 𝓜 S M :=
  mkCurve (loop := c.loop)
    (toFun := fun t => c.toFun (g t))
    (periodic := fun h t => by
      show c.toFun (g (t + 1)) = c.toFun (g t)
      rw [hloop h t, (curve_periodic c) h])
    (eq_projIcc := fun h t => by
      show c.toFun (g t) = c.toFun (g (projIcc 0 1 zero_le_one t))
      have hm := strictMono_of_deriv_pos hg'
      obtain ⟨h0, h1⟩ := harc h
      have key : projIcc (0 : ℝ) 1 zero_le_one (g t) =
          projIcc (0 : ℝ) 1 zero_le_one (g (projIcc 0 1 zero_le_one t)) := by
        rcases le_total t 0 with ht | ht
        · have e : ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) = 0 := by
            rw [projIcc_of_le_left _ ht]
          rw [e, h0, projIcc_of_le_left _ ((hm.monotone ht).trans_eq h0),
            projIcc_of_le_left _ le_rfl]
        rcases le_total t 1 with ht1 | ht1
        · rw [projIcc_of_mem _ ⟨ht, ht1⟩]
        · have e : ((projIcc (0 : ℝ) 1 zero_le_one t : Icc (0 : ℝ) 1) : ℝ) = 1 := by
            rw [projIcc_of_right_le _ ht1]
          rw [e, h1, projIcc_of_right_le _ (h1.symm.trans_le (hm.monotone ht1)),
            projIcc_of_right_le _ le_rfl]
      rw [(curve_eq_projIcc c) h (g t), (curve_eq_projIcc c) h (g (projIcc 0 1 zero_le_one t)),
        key])
    (contMDiffOn :=
      (curve_contMDiffOn c).comp hg.contMDiff.contMDiffOn
        (mapsTo_domain_of_strictMono c (strictMono_of_deriv_pos hg') harc))
    (mfderivWithin_ne_zero := fun t ht h0 => by
      have hD := mapsTo_domain_of_strictMono c (strictMono_of_deriv_pos hg') harc
      have hu : UniqueDiffWithinAt ℝ (MarkedCurve.domain c.loop) t :=
        uniqueDiffOn_domain c.loop t ht
      have hcd : MDifferentiableWithinAt 𝓘(ℝ) 𝓜 c.toFun (MarkedCurve.domain c.loop) (g t) :=
        ((curve_contMDiffOn c) _ (hD ht)).mdifferentiableWithinAt (by simp)
      have hf : HasFDerivAt g (deriv g t • ContinuousLinearMap.id ℝ ℝ) t := by
        have h1 := ((hg.differentiable (by simp)) t).hasDerivAt.hasFDerivAt
        have e : ContinuousLinearMap.toSpanSingleton ℝ (deriv g t) =
            deriv g t • ContinuousLinearMap.id ℝ ℝ :=
          ContinuousLinearMap.ext_ring (by simp)
        rwa [e] at h1
      have hgd : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) g (MarkedCurve.domain c.loop) t :=
        mdifferentiableWithinAt_iff_differentiableWithinAt.2
          hf.differentiableAt.differentiableWithinAt
      have key := mfderivWithin_comp t hcd hgd (fun x hx => hD hx)
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
      have hder : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) g (MarkedCurve.domain c.loop) t =
          deriv g t • ContinuousLinearMap.id ℝ ℝ :=
        hf.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin
          (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)
      rw [hder] at key
      have e : mfderivWithin 𝓘(ℝ) 𝓜 (c.toFun ∘ g) (MarkedCurve.domain c.loop) t (1 : ℝ) =
          deriv g t • mfderivWithin 𝓘(ℝ) 𝓜 c.toFun (MarkedCurve.domain c.loop) (g t) (1 : ℝ) := by
        rw [key]
        exact (mfderivWithin 𝓘(ℝ) 𝓜 c.toFun (MarkedCurve.domain c.loop) (g t)).map_smul
          (deriv g t) (1 : ℝ)
      have e2 : mfderivWithin 𝓘(ℝ) 𝓜 (c.toFun ∘ g) (MarkedCurve.domain c.loop) t = 0 := h0
      rw [e2] at e
      have e3 : mfderivWithin 𝓘(ℝ) 𝓜 c.toFun (MarkedCurve.domain c.loop) (g t) (1 : ℝ) = 0 :=
        (smul_eq_zero.1 (e.symm.trans rfl)).resolve_left (hg' t).ne'
      apply (curve_mfderivWithin_ne_zero c) (g t) (hD ht)
      exact ContinuousLinearMap.ext_ring (e3.trans rfl))
    (mem_marked := fun h => by
      obtain ⟨h0, h1⟩ := harc h
      show c.toFun (g 0) ∈ M ∧ c.toFun (g 1) ∈ M
      rw [h0, h1]
      exact (curve_mem_marked c) h)
    (notMem_marked := fun t ht => by
      show c.toFun (g t) ∉ M
      rcases ht with h | ht
      · exact (curve_notMem_marked c) _ (Or.inl h)
      · cases hc : c.loop
        · obtain ⟨h0, h1⟩ := harc hc
          have hm := strictMono_of_deriv_pos hg'
          exact (curve_notMem_marked c) _
            (Or.inr ⟨lt_of_eq_of_lt h0.symm (hm ht.1), lt_of_lt_of_eq (hm ht.2) h1⟩)
        · exact (curve_notMem_marked c) _ (Or.inl hc))

/-- The straight-line family from the identity of the line to the map `φ`. -/
def lineFamily (φ : ℝ → ℝ) (s t : ℝ) : ℝ := (1 - s) * t + s * φ t

/-- Every member of the straight-line family to a smooth map is smooth. -/
theorem contDiff_lineFamily {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (s : ℝ) :
    ContDiff ℝ ∞ (lineFamily φ s) :=
  (contDiff_const.mul contDiff_id).add (contDiff_const.mul hφ)

/-- Every member of the straight-line family to a map with positive derivative has positive
derivative. -/
theorem deriv_lineFamily_pos {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) : 0 < deriv (lineFamily φ s) t := by
  have hd : HasDerivAt (lineFamily φ s) ((1 - s) * 1 + s * deriv φ t) t :=
    ((hasDerivAt_id t).const_mul (1 - s)).add
      (((hφ.differentiable (by simp)) t).hasDerivAt.const_mul s)
  rw [hd.deriv]
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · subst h1
    simpa using hφ' t
  · nlinarith [mul_nonneg hs.1 (hφ' t).le]

/-- **A curve is homotopic to each of its reparametrisations**: if `φ` is a smooth map of the
line with positive derivative, which fixes `0` and `1` for an arc and commutes with the
translation by `1` for a loop, then a curve `c` is homotopic to every curve with the
parametrisation `c ∘ φ`. So the choice of the parametrisation of a curve does not matter. -/
theorem homotopic_of_reparam (c d : MarkedCurve 𝓜 S M) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ∀ t, 0 < deriv φ t) (harc : c.loop = false → φ 0 = 0 ∧ φ 1 = 1)
    (hloop : c.loop = true → ∀ t, φ (t + 1) = φ t + 1) (hd : ∀ t, d.toFun t = c.toFun (φ t)) :
    c.Homotopic d := by
  have hends : ∀ s : ℝ, c.loop = false → lineFamily φ s 0 = 0 ∧ lineFamily φ s 1 = 1 :=
    fun s h => by simp [lineFamily, (harc h).1, (harc h).2]
  have hadd : ∀ s : ℝ, c.loop = true → ∀ t, lineFamily φ s (t + 1) = lineFamily φ s t + 1 :=
    fun s h t => by
      simp only [lineFamily, hloop h t]
      ring
  refine ⟨fun s : I => reparam c (lineFamily φ s) (contDiff_lineFamily hφ s)
    (deriv_lineFamily_pos hφ hφ' s.2) (hends s) (hadd s), ⟨fun _ => rfl, ?_, fun h s => ?_⟩, ?_,
    Or.inl ?_⟩
  · have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ => lineFamily φ p.1 p.2) :=
      (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
        (contDiff_fst.mul (hφ.comp contDiff_snd))).contMDiff
    have hmaps : MapsTo (fun p : ℝ × ℝ => lineFamily φ p.1 p.2)
        (Icc 0 1 ×ˢ MarkedCurve.domain c.loop) (MarkedCurve.domain c.loop) := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      exact mapsTo_domain_of_strictMono c
        (strictMono_of_deriv_pos (deriv_lineFamily_pos hφ hφ' hs)) (hends s) ht
    show ContMDiffOn _ _ _ _ (Icc 0 1 ×ˢ MarkedCurve.domain c.loop)
    refine ((curve_contMDiffOn c).comp hF.contMDiffOn hmaps).congr ?_
    rintro ⟨s, t⟩ ⟨hs, -⟩
    show c.toFun (lineFamily φ ((projIcc 0 1 zero_le_one s : I) : ℝ) t) =
      c.toFun (lineFamily φ s t)
    rw [projIcc_of_mem _ hs]
  · have e := hends s h
    have e0 := hends ((0 : I) : ℝ) h
    refine ⟨?_, ?_⟩
    · show c.toFun (lineFamily φ s 0) = c.toFun (lineFamily φ ((0 : I) : ℝ) 0)
      rw [e.1, e0.1]
    · show c.toFun (lineFamily φ s 1) = c.toFun (lineFamily φ ((0 : I) : ℝ) 1)
      rw [e.2, e0.2]
  · apply curve_eq_of_toFun_eq
    funext t
    show c.toFun (lineFamily φ ((0 : I) : ℝ) t) = c.toFun t
    simp [lineFamily]
  · funext t
    show c.toFun (lineFamily φ ((1 : I) : ℝ) t) = d.toFun t
    simp [lineFamily, hd]

end Curves

section Multicurves

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold 𝓜 ∞ S] {M : Set S}

open Classical in
/-- **Homotopy of multicurves is the relation of Mathlib between multisets** which lifts the
homotopy of curves: the two multicurves are built up together, by adding a curve to the first
and a homotopic curve to the second. -/
theorem homotopicMulticurves_iff_rel (X Y : Multiset (MarkedCurve 𝓜 S M)) :
    HomotopicMulticurves X Y ↔ Multiset.Rel MarkedCurve.Homotopic X Y := by
  constructor
  · rintro ⟨e, he⟩
    have hX : (Finset.univ : Finset X).val.map (fun x : X => x.1) = X :=
      Multiset.map_univ_coe X
    have hY : (Finset.univ : Finset X).val.map (fun x : X => (e x).1) = Y := by
      have h1 : (Finset.univ : Finset X).val.map (fun x : X => (e x).1) =
          ((Finset.univ : Finset X).val.map e).map (fun y : Y => y.1) := by
        rw [Multiset.map_map]
        rfl
      rw [h1, Multiset.map_univ_val_equiv e]
      exact Multiset.map_univ_coe Y
    rw [← hX, ← hY]
    exact Multiset.rel_map.2 (Multiset.rel_refl_of_refl_on fun x _ => he x)
  · intro h
    induction X using Multiset.induction_on generalizing Y with
    | empty =>
      obtain rfl : Y = 0 := Multiset.rel_zero_left.1 h
      exact ⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x⟩
    | cons a X ih =>
      obtain ⟨b, Y₀, hab, hr, rfl⟩ := Multiset.rel_cons_left.1 h
      obtain ⟨e₀, he₀⟩ := ih Y₀ hr
      refine ⟨Multiset.consEquiv.trans (e₀.optionCongr.trans Multiset.consEquiv.symm),
        fun x => ?_⟩
      obtain ⟨y, rfl⟩ := Multiset.consEquiv.symm.surjective x
      rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.trans_apply]
      cases y with
      | none => exact hab
      | some x₀ => exact he₀ x₀

/-- Homotopy of multicurves is reflexive. -/
theorem homotopicMulticurves_refl (X : Multiset (MarkedCurve 𝓜 S M)) :
    HomotopicMulticurves X X :=
  (homotopicMulticurves_iff_rel X X).2 (Multiset.rel_refl_of_refl_on fun x _ => homotopic_refl x)

/-- Homotopy of multicurves is symmetric. -/
theorem homotopicMulticurves_symm {X Y : Multiset (MarkedCurve 𝓜 S M)}
    (h : HomotopicMulticurves X Y) : HomotopicMulticurves Y X :=
  (homotopicMulticurves_iff_rel Y X).2
    ((Multiset.rel_flip.2 ((homotopicMulticurves_iff_rel X Y).1 h)).mono
      fun _ _ _ _ hab => homotopic_symm hab)

/-- Homotopy of multicurves is transitive. -/
theorem homotopicMulticurves_trans {X Y Z : Multiset (MarkedCurve 𝓜 S M)}
    (h₁ : HomotopicMulticurves X Y) (h₂ : HomotopicMulticurves Y Z) :
    HomotopicMulticurves X Z := by
  have : IsTrans (MarkedCurve 𝓜 S M) MarkedCurve.Homotopic := ⟨fun _ _ _ => homotopic_trans⟩
  exact (homotopicMulticurves_iff_rel X Z).2
    (((homotopicMulticurves_iff_rel X Y).1 h₁).trans _ ((homotopicMulticurves_iff_rel Y Z).1 h₂))

/-- **Homotopy of multicurves is an equivalence relation.** -/
theorem homotopicMulticurves_equivalence :
    Equivalence (HomotopicMulticurves :
      Multiset (MarkedCurve 𝓜 S M) → Multiset (MarkedCurve 𝓜 S M) → Prop) :=
  ⟨homotopicMulticurves_refl, homotopicMulticurves_symm, homotopicMulticurves_trans⟩

/-- **Homotopic multicurves have the same number of curves**, repetitions counted. -/
theorem card_eq_of_homotopicMulticurves {X Y : Multiset (MarkedCurve 𝓜 S M)}
    (h : HomotopicMulticurves X Y) : Multiset.card X = Multiset.card Y :=
  Multiset.card_eq_card_of_rel ((homotopicMulticurves_iff_rel X Y).1 h)

/-- Only the empty multicurve is homotopic to the empty multicurve. -/
theorem homotopicMulticurves_zero_left (Y : Multiset (MarkedCurve 𝓜 S M)) :
    HomotopicMulticurves 0 Y ↔ Y = 0 := by
  rw [homotopicMulticurves_iff_rel, Multiset.rel_zero_left]

/-- **A curve as a multicurve**: the multicurves of two single curves are homotopic exactly when
the two curves are homotopic. -/
theorem homotopicMulticurves_singleton_iff (x y : MarkedCurve 𝓜 S M) :
    HomotopicMulticurves {x} {y} ↔ x.Homotopic y := by
  rw [homotopicMulticurves_iff_rel, ← Multiset.cons_zero, ← Multiset.cons_zero,
    Multiset.rel_cons_left]
  constructor
  · rintro ⟨b, Y, hxb, hY, hb⟩
    obtain rfl : Y = 0 := Multiset.rel_zero_left.1 hY
    rw [Multiset.cons_zero, Multiset.cons_zero, Multiset.singleton_inj] at hb
    rw [hb]
    exact hxb
  · intro h
    exact ⟨y, 0, h, Multiset.rel_zero_left.2 rfl, rfl⟩

/-- The union of homotopic multicurves: homotopies of multicurves add up. -/
theorem homotopicMulticurves_add {X Y X' Y' : Multiset (MarkedCurve 𝓜 S M)}
    (h : HomotopicMulticurves X Y) (h' : HomotopicMulticurves X' Y') :
    HomotopicMulticurves (X + X') (Y + Y') :=
  (homotopicMulticurves_iff_rel _ _).2
    (((homotopicMulticurves_iff_rel X Y).1 h).add ((homotopicMulticurves_iff_rel X' Y').1 h'))

/-- Replacing one curve of a multicurve by a homotopic curve gives a homotopic multicurve. -/
theorem homotopicMulticurves_cons {x y : MarkedCurve 𝓜 S M} (h : x.Homotopic y)
    (X : Multiset (MarkedCurve 𝓜 S M)) : HomotopicMulticurves (x ::ₘ X) (y ::ₘ X) :=
  (homotopicMulticurves_iff_rel _ _).2
    (Multiset.rel_cons_left.2 ⟨y, X, h, Multiset.rel_refl_of_refl_on fun z _ => homotopic_refl z,
      rfl⟩)

/-- **Repetitions count**: a curve taken `m` times and a curve taken `n` times are homotopic
multicurves only if `m = n`. -/
theorem eq_of_homotopicMulticurves_replicate {x y : MarkedCurve 𝓜 S M} {m n : ℕ}
    (h : HomotopicMulticurves (Multiset.replicate m x) (Multiset.replicate n y)) : m = n := by
  simpa using card_eq_of_homotopicMulticurves h

/-- A curve is not homotopic, as a multicurve, to the same curve taken twice. -/
theorem not_homotopicMulticurves_pair (x : MarkedCurve 𝓜 S M) :
    ¬ HomotopicMulticurves {x} {x, x} := fun h => by
  simpa using card_eq_of_homotopicMulticurves h

/-- A multicurve is homotopic to the multicurve of its curves run backwards. -/
theorem homotopicMulticurves_map_reverse (X : Multiset (MarkedCurve 𝓜 S M)) :
    HomotopicMulticurves X (X.map reverse) := by
  rw [homotopicMulticurves_iff_rel]
  have h := Multiset.rel_map (p := MarkedCurve.Homotopic) (s := X) (t := X)
    (f := fun c : MarkedCurve 𝓜 S M => c) (g := reverse)
  rw [Multiset.map_id'] at h
  exact h.2 (Multiset.rel_refl_of_refl_on fun c _ => homotopic_reverse c)

end Multicurves

section Plane

attribute [local instance] PlanePath.fact_finrank_plane

variable {M : Set (ℝ × ℝ)}

/-- The arc of the plane along a smooth path `γ` with non-zero velocity on `[0, 1]`, from a
marked point to a marked point, which meets no marked point in between. -/
def planeArc (γ : ℝ → ℝ × ℝ) (hγ : ContDiff ℝ ∞ γ) (hd : ∀ t ∈ Icc (0 : ℝ) 1, deriv γ t ≠ 0)
    (h0 : γ 0 ∈ M) (h1 : γ 1 ∈ M) (hM : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ M) :
    MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) M :=
  mkCurve (loop := false)
    (toFun := fun t => γ (projIcc 0 1 zero_le_one t))
    (periodic := fun h => by cases h)
    (eq_projIcc := fun _ t => by
      rw [projIcc_of_mem zero_le_one (projIcc 0 1 zero_le_one t).2])
    (contMDiffOn := by
      rw [contMDiffOn_iff_contDiffOn]
      refine hγ.contDiffOn.congr fun t ht => ?_
      simp only [MarkedCurve.domain, Bool.false_eq_true, if_false] at ht
      rw [projIcc_of_mem _ ht])
    (mfderivWithin_ne_zero := fun t ht => by
      simp only [MarkedCurve.domain, Bool.false_eq_true, if_false] at ht ⊢
      exact PlanePath.mfderivWithin_ne_zero (hγ.differentiable (by simp) t)
        (fun u hu => by rw [projIcc_of_mem _ hu]) ht (uniqueDiffOn_Icc zero_lt_one t ht)
        (hd t ht))
    (mem_marked := fun _ => by
      rw [projIcc_of_mem _ (left_mem_Icc.2 zero_le_one),
        projIcc_of_mem _ (right_mem_Icc.2 zero_le_one)]
      exact ⟨h0, h1⟩)
    (notMem_marked := fun t ht => by
      rcases ht with h | ht
      · cases h
      · rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
        exact hM t ht)

/-- **Plane arcs joined by a smooth family of paths are homotopic.** Let `Γ s`, `s ∈ [0, 1]`,
be a family of paths of the plane, smooth in both variables, each with non-zero velocity on
`[0, 1]`, with the same end points, and meeting no marked point in between. Then an arc along
`Γ 0` is homotopic to an arc along `Γ 1`. -/
theorem homotopic_of_planeFamily (c d : MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) M) (hc : c.loop = false)
    (hdl : d.loop = false) (Γ : ℝ → ℝ → ℝ × ℝ)
    (hΓ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Γ p.1 p.2))
    (hvel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, deriv (Γ s) t ≠ 0)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, Γ s 0 = c.toFun 0) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, Γ s 1 = c.toFun 1)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, Γ s t ∉ M)
    (hc0 : ∀ t ∈ Icc (0 : ℝ) 1, c.toFun t = Γ 0 t)
    (hd1 : ∀ t ∈ Icc (0 : ℝ) 1, d.toFun t = Γ 1 t) : c.Homotopic d := by
  have hslice : ∀ s : ℝ, ContDiff ℝ ∞ (Γ s) := fun s =>
    hΓ.comp (contDiff_const.prodMk contDiff_id)
  have hm := (curve_mem_marked c) hc
  obtain ⟨F, hFl, hF⟩ : ∃ F : I → MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) M, (∀ s, (F s).loop = false) ∧
      ∀ (s : I) (t : ℝ), (F s).toFun t = Γ s (projIcc 0 1 zero_le_one t) :=
    ⟨fun s => planeArc (Γ s) (hslice s) (hvel s s.2) (by rw [h0 s s.2]; exact hm.1)
      (by rw [h1 s s.2]; exact hm.2) (hM s s.2), fun _ => rfl, fun _ _ => rfl⟩
  have e0 : ((projIcc (0 : ℝ) 1 zero_le_one 0 : I) : ℝ) = 0 := by
    rw [projIcc_left zero_le_one]
  have e1 : ((projIcc (0 : ℝ) 1 zero_le_one 1 : I) : ℝ) = 1 := by
    rw [projIcc_right zero_le_one]
  refine ⟨F, ⟨fun s => (hFl s).trans (hFl 0).symm, ?_, fun _ s => ⟨?_, ?_⟩⟩, ?_, Or.inl ?_⟩
  · rw [contMDiffOn_iff_contDiffOn]
    refine hΓ.contDiffOn.congr ?_
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa [hFl, MarkedCurve.domain] using ht
    show (F (projIcc 0 1 zero_le_one s)).toFun t = Γ s t
    rw [hF, projIcc_of_mem _ hs, projIcc_of_mem _ ht']
  · rw [hF, hF, e0, Set.Icc.coe_zero, h0 s s.2, h0 0 (left_mem_Icc.2 zero_le_one)]
  · rw [hF, hF, e1, Set.Icc.coe_zero, h1 s s.2, h1 0 (left_mem_Icc.2 zero_le_one)]
  · apply curve_eq_of_toFun_eq
    funext t
    rw [hF, (curve_eq_projIcc c) hc t, hc0 _ (projIcc 0 1 zero_le_one t).2, Set.Icc.coe_zero]
  · funext t
    rw [hF, (curve_eq_projIcc d) hdl t, hd1 _ (projIcc 0 1 zero_le_one t).2, Set.Icc.coe_one]

/-- The integer points of the first axis of the plane: an infinite set of marked points. -/
def axisPoints : Set (ℝ × ℝ) := range fun n : ℤ => ((n : ℝ), (0 : ℝ))

/-- A point of the plane whose first coordinate lies strictly between two consecutive integers
is not an integer point of the axis. -/
theorem notMem_axisPoints {n : ℤ} {t y : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((n : ℝ) + t, y) ∉ axisPoints := by
  rintro ⟨m, hm⟩
  have h : (m : ℝ) = n + t := congrArg Prod.fst hm
  have h1 : (n : ℝ) < m := by rw [h]; linarith [ht.1]
  have h2 : (m : ℝ) < n + 1 := by rw [h]; linarith [ht.2]
  have h3 : n < m := by exact_mod_cast h1
  have h4 : m < n + 1 := by exact_mod_cast h2
  omega

/-- The velocity of the graph of a smooth function over a unit interval of the axis. -/
theorem deriv_graph (n : ℤ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun u : ℝ => ((n : ℝ) + u, f u)) t = (1, deriv f t) := by
  have h1 : HasDerivAt (fun u : ℝ => (n : ℝ) + u) 1 t := (hasDerivAt_id t).const_add _
  exact (HasDerivAt.prodMk h1 (hf.differentiable (by simp) t).hasDerivAt).deriv

/-- **The arcs over an interval of the axis.** In the plane with the integer points of the axis
marked, the graph of a smooth function `f` with `f 0 = f 1 = 0`, moved over the interval
`[n, n + 1]`, is an arc from the marked point `(n, 0)` to the marked point `(n + 1, 0)`. -/
def axisArc (n : ℤ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) axisPoints :=
  planeArc (fun u : ℝ => ((n : ℝ) + u, f u)) ((contDiff_const.add contDiff_id).prodMk hf)
    (fun t _ h => by
      rw [deriv_graph n hf] at h
      exact one_ne_zero (congrArg Prod.fst h))
    ⟨n, by simp [h0]⟩ ⟨n + 1, by simp [h1]⟩ (fun _ ht => notMem_axisPoints ht)

/-- The points of an arc over an interval of the axis. -/
theorem axisArc_apply (n : ℤ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) (h1 : f 1 = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (axisArc n f hf h0 h1).toFun t = ((n : ℝ) + t, f t) := by
  show ((n : ℝ) + (projIcc (0 : ℝ) 1 zero_le_one t : ℝ), f (projIcc (0 : ℝ) 1 zero_le_one t)) = _
  rw [projIcc_of_mem _ ht]

/-- An arc over an interval of the axis is an arc. -/
theorem axisArc_loop (n : ℤ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    (axisArc n f hf h0 h1).loop = false :=
  rfl

/-- **Example: two arcs between the same two marked points, on the same side of the axis
or not, are homotopic**: the graphs over `[n, n + 1]` of any two smooth functions which vanish
at `0` and at `1`. The homotopy is the family of the graphs of `(1 - s) f + s g`. -/
theorem homotopic_axisArc (n : ℤ) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : f 1 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    (axisArc n f hf hf0 hf1).Homotopic (axisArc n g hg hg0 hg1) := by
  have hmix : ∀ s : ℝ, ContDiff ℝ ∞ fun u : ℝ => (1 - s) * f u + s * g u := fun s =>
    (contDiff_const.mul hf).add (contDiff_const.mul hg)
  refine homotopic_of_planeFamily _ _ rfl rfl
    (fun s u => ((n : ℝ) + u, (1 - s) * f u + s * g u)) ?_ (fun s _ t _ h => ?_)
    (fun s _ => ?_) (fun s _ => ?_) (fun s _ t ht => notMem_axisPoints ht) (fun t ht => ?_)
    (fun t ht => ?_)
  · exact (contDiff_const.add contDiff_snd).prodMk
      (((contDiff_const.sub contDiff_fst).mul (hf.comp contDiff_snd)).add
        (contDiff_fst.mul (hg.comp contDiff_snd)))
  · rw [deriv_graph n (hmix s)] at h
    exact one_ne_zero (congrArg Prod.fst h)
  · rw [axisArc_apply n hf hf0 hf1 (left_mem_Icc.2 zero_le_one)]
    simp [hf0, hg0]
  · rw [axisArc_apply n hf hf0 hf1 (right_mem_Icc.2 zero_le_one)]
    simp [hf1, hg1]
  · rw [axisArc_apply n hf hf0 hf1 ht]
    simp
  · rw [axisArc_apply n hg hg0 hg1 ht]
    simp

/-- **Non-example: arcs over different intervals of the axis are not homotopic**, because their
end points differ. -/
theorem not_homotopic_axisArc {m n : ℤ} (hmn : m ≠ n) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    ¬ (axisArc m f hf hf0 hf1).Homotopic (axisArc n g hg hg0 hg1) := by
  intro h
  have e := ends_eq_of_homotopic h rfl
  rw [axisArc_apply m hf hf0 hf1 (left_mem_Icc.2 zero_le_one),
    axisArc_apply m hf hf0 hf1 (right_mem_Icc.2 zero_le_one),
    axisArc_apply n hg hg0 hg1 (left_mem_Icc.2 zero_le_one),
    axisArc_apply n hg hg0 hg1 (right_mem_Icc.2 zero_le_one)] at e
  have hmem : (((m : ℝ) + 0, f 0) : ℝ × ℝ) ∈
      ({((n : ℝ) + 0, g 0), ((n : ℝ) + 1, g 1)} : Set (ℝ × ℝ)) := by
    rw [← e]
    exact mem_insert _ _
  have hmem' : (((m : ℝ) + 1, f 1) : ℝ × ℝ) ∈
      ({((n : ℝ) + 0, g 0), ((n : ℝ) + 1, g 1)} : Set (ℝ × ℝ)) := by
    rw [← e]
    exact mem_insert_of_mem _ rfl
  have c1 : (m : ℝ) = n ∨ (m : ℝ) = n + 1 := by
    rcases hmem with h | h
    · exact Or.inl (by simpa using congrArg Prod.fst h)
    · exact Or.inr (by simpa using congrArg Prod.fst h)
  have c2 : (m : ℝ) + 1 = n ∨ (m : ℝ) + 1 = n + 1 := by
    rcases hmem' with h | h
    · exact Or.inl (by simpa using congrArg Prod.fst h)
    · exact Or.inr (by simpa using congrArg Prod.fst h)
  have c1' : m = n ∨ m = n + 1 := by
    rcases c1 with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have c2' : m + 1 = n ∨ m + 1 = n + 1 := by
    rcases c2 with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  omega

/-- **Example of homotopic multicurves.** With the integer points of the axis marked, two arcs
over `[0, 1]` and `[1, 2]` form a multicurve which is homotopic to the multicurve of any other
two such arcs, listed in the other order: the bijection exchanges the two places. -/
theorem homotopicMulticurves_axisArc_pair {f g f' g' : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (hf' : ContDiff ℝ ∞ f') (hf'0 : f' 0 = 0) (hf'1 : f' 1 = 0) (hg' : ContDiff ℝ ∞ g')
    (hg'0 : g' 0 = 0) (hg'1 : g' 1 = 0) :
    HomotopicMulticurves {axisArc 0 f hf hf0 hf1, axisArc 1 g hg hg0 hg1}
      {axisArc 1 g' hg' hg'0 hg'1, axisArc 0 f' hf' hf'0 hf'1} := by
  rw [Multiset.pair_comm (axisArc 1 g' hg' hg'0 hg'1)]
  exact homotopicMulticurves_add (X := {axisArc 0 f hf hf0 hf1})
    (Y := {axisArc 0 f' hf' hf'0 hf'1})
    ((homotopicMulticurves_singleton_iff _ _).2 (homotopic_axisArc 0 hf hf0 hf1 hf' hf'0 hf'1))
    ((homotopicMulticurves_singleton_iff _ _).2 (homotopic_axisArc 1 hg hg0 hg1 hg' hg'0 hg'1))

/-- **Non-example: the same number of curves is not enough.** An arc over `[0, 1]` taken twice
is not homotopic, as a multicurve, to this arc together with an arc over `[1, 2]`: no bijection
sends the second arc to a homotopic arc. -/
theorem not_homotopicMulticurves_axisArc {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0)
    (hf1 : f 1 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (hg1 : g 1 = 0) :
    ¬ HomotopicMulticurves {axisArc 0 f hf hf0 hf1, axisArc 0 f hf hf0 hf1}
      {axisArc 0 f hf hf0 hf1, axisArc 1 g hg hg0 hg1} := by
  intro h
  rw [homotopicMulticurves_iff_rel] at h
  have hmem : axisArc 1 g hg hg0 hg1 ∈
      ({axisArc 0 f hf hf0 hf1, axisArc 1 g hg hg0 hg1} :
        Multiset (MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) axisPoints)) := by simp
  obtain ⟨a, ha, hab⟩ := Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 h) hmem
  have ha' : a = axisArc 0 f hf hf0 hf1 := by simpa using ha
  rw [ha'] at hab
  exact not_homotopic_axisArc (by norm_num) hf hf0 hf1 hg hg0 hg1 hab

/-- **Non-example: a curve cannot be pushed across marked points.** In the plane with all the
points of the first axis marked, a curve whose middle point lies above the axis is not
homotopic to a curve whose middle point lies below: during a homotopy the middle point moves
continuously and does not meet the axis. -/
theorem not_homotopic_of_sides {c d : MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) {p : ℝ × ℝ | p.2 = 0}}
    (hc : 0 < (c.toFun (1 / 2)).2) (hd : (d.toFun (1 / 2)).2 < 0) : ¬ c.Homotopic d := by
  rintro ⟨F, hF, h0, h1⟩
  have hmid : (1 / 2 : ℝ) ∈ MarkedCurve.domain (F 0).loop := by
    cases (F 0).loop
    · simp only [MarkedCurve.domain, Bool.false_eq_true, if_false]
      exact ⟨by norm_num, by norm_num⟩
    · simp [MarkedCurve.domain]
  have hcont : Continuous fun s : I => ((F s).toFun (1 / 2)).2 := by
    have h2 : Continuous fun s : I => ((s : ℝ), (1 / 2 : ℝ)) :=
      continuous_subtype_val.prodMk continuous_const
    have h3 : Continuous fun s : I => (F (projIcc 0 1 zero_le_one (s : ℝ))).toFun (1 / 2) :=
      hF.2.1.continuousOn.comp_continuous h2 fun s => ⟨s.2, hmid⟩
    simp only [projIcc_val] at h3
    exact continuous_snd.comp h3
  have e0 : 0 < ((F 0).toFun (1 / 2)).2 := by
    rw [h0]
    exact hc
  have e1 : ((F 1).toFun (1 / 2)).2 < 0 := by
    rcases h1 with h1 | h1
    · rw [h1]
      exact hd
    · rw [h1]
      norm_num
      exact hd
  obtain ⟨s, hs⟩ := intermediate_value_univ (1 : I) 0 hcont ⟨e1.le, e0.le⟩
  exact curve_notMem_marked (F s) (1 / 2) (Or.inr ⟨by norm_num, by norm_num⟩) hs

/-- The arch of height `h / 4` over the segment from `(0, 0)` to `(1, 0)`, an arc of the plane
with all the points of the first axis marked. -/
def archArc (h : ℝ) (hh : h ≠ 0) : MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) {p : ℝ × ℝ | p.2 = 0} :=
  planeArc (PlanePath.arch 0 1 h) (PlanePath.contDiff_arch 0 1 h)
    (fun t _ => PlanePath.deriv_arch_ne_zero one_ne_zero 0 h t)
    (by simp [PlanePath.arch_zero]) (by simp [PlanePath.arch_one])
    (fun _ ht => PlanePath.arch_snd_ne_zero hh ht 0 1)

/-- **Non-example: with the whole axis marked, the arch above the axis and the arch below,
between the same two marked points, are not homotopic.** When only the integer points of the
axis are marked they are homotopic (`homotopic_axisArc`). -/
theorem not_homotopic_archArc :
    ¬ (archArc 1 one_ne_zero).Homotopic (archArc (-1) (neg_ne_zero.2 one_ne_zero)) := by
  have hmid : ((projIcc (0 : ℝ) 1 zero_le_one (1 / 2) : I) : ℝ) = 1 / 2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one (⟨by norm_num, by norm_num⟩ :
      (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1))
  refine not_homotopic_of_sides ?_ ?_
  · show 0 < (PlanePath.arch 0 1 1 (projIcc (0 : ℝ) 1 zero_le_one (1 / 2))).2
    rw [hmid, PlanePath.arch_snd]
    norm_num
  · show (PlanePath.arch 0 1 (-1) (projIcc (0 : ℝ) 1 zero_le_one (1 / 2))).2 < 0
    rw [hmid, PlanePath.arch_snd]
    norm_num

/-- The loop of the plane along a smooth path `γ` of period `1` with non-zero velocity which
meets no marked point. -/
def planeLoop (γ : ℝ → ℝ × ℝ) (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ 1)
    (hd : ∀ t, deriv γ t ≠ 0) (hM : ∀ t, γ t ∉ M) : MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) M :=
  mkCurve (loop := true)
    (toFun := γ)
    (periodic := fun _ => hper)
    (eq_projIcc := fun h => by cases h)
    (contMDiffOn := hγ.contMDiff.contMDiffOn)
    (mfderivWithin_ne_zero := fun t _ => by
      simp only [MarkedCurve.domain, if_true]
      exact PlanePath.mfderivWithin_ne_zero (hγ.differentiable (by simp) t) (fun _ _ => rfl)
        (mem_univ t) uniqueDiffWithinAt_univ (hd t))
    (mem_marked := fun h => by cases h)
    (notMem_marked := fun t _ => hM t)

/-- **Plane loops joined by a smooth family of closed paths are homotopic.** Let `Γ s`,
`s ∈ [0, 1]`, be a family of paths of the plane of period `1`, smooth in both variables, each
with non-zero velocity and meeting no marked point. Then the loop along `Γ 0` is homotopic to
the loop along `Γ 1`. -/
theorem homotopic_of_planeLoopFamily (c d : MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) M)
    (Γ : ℝ → ℝ → ℝ × ℝ) (hΓ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Γ p.1 p.2))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (Γ s) 1)
    (hvel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, deriv (Γ s) t ≠ 0)
    (hM : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, Γ s t ∉ M) (hc0 : c.toFun = Γ 0) (hd1 : d.toFun = Γ 1) :
    c.Homotopic d := by
  have hslice : ∀ s : ℝ, ContDiff ℝ ∞ (Γ s) := fun s =>
    hΓ.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨F, hFl, hF⟩ : ∃ F : I → MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) M, (∀ s, (F s).loop = true) ∧
      ∀ s : I, (F s).toFun = Γ s :=
    ⟨fun s => planeLoop (Γ s) (hslice s) (hper s s.2) (hvel s s.2) (hM s s.2), fun _ => rfl,
      fun _ => rfl⟩
  refine ⟨F, ⟨fun s => (hFl s).trans (hFl 0).symm, ?_, fun h => ?_⟩, ?_, Or.inl ?_⟩
  · rw [contMDiffOn_iff_contDiffOn]
    refine hΓ.contDiffOn.congr ?_
    rintro ⟨s, t⟩ ⟨hs, -⟩
    show (F (projIcc 0 1 zero_le_one s)).toFun t = Γ s t
    rw [hF, projIcc_of_mem _ hs]
  · rw [hFl 0] at h
    cases h
  · apply curve_eq_of_toFun_eq
    rw [hF, hc0, Set.Icc.coe_zero]
  · rw [hF, hd1, Set.Icc.coe_one]

/-- The circle of radius `ρ` around the origin of the plane, run once over `[0, 1]`. -/
def circlePath (ρ t : ℝ) : ℝ × ℝ := (ρ * Real.cos (2 * Real.pi * t), ρ * Real.sin (2 * Real.pi * t))

/-- The circles around the origin are smooth in the radius and the parameter together. -/
theorem contDiff_circlePath {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => circlePath (ρ p) p.2 :=
  (hρ.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).prodMk
    (hρ.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))

/-- The circles around the origin have period `1`. -/
theorem periodic_circlePath (ρ : ℝ) : Function.Periodic (circlePath ρ) 1 := fun t => by
  simp only [circlePath, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A circle of non-zero radius around the origin does not pass through the origin. -/
theorem circlePath_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) : circlePath ρ t ≠ (0, 0) := fun h => by
  have h1 : ρ * Real.cos (2 * Real.pi * t) = 0 := congrArg Prod.fst h
  have h2 : ρ * Real.sin (2 * Real.pi * t) = 0 := congrArg Prod.snd h
  have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [(mul_eq_zero.1 h1).resolve_left hρ, (mul_eq_zero.1 h2).resolve_left hρ] at h3
  norm_num at h3

/-- A circle of non-zero radius around the origin has non-zero velocity. -/
theorem deriv_circlePath_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) : deriv (circlePath ρ) t ≠ 0 := by
  have hlin : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h1 : HasDerivAt (fun u : ℝ => ρ * Real.cos (2 * Real.pi * u))
      (ρ * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi))) t :=
    ((Real.hasDerivAt_cos _).comp t hlin).const_mul ρ
  have h2 : HasDerivAt (fun u : ℝ => ρ * Real.sin (2 * Real.pi * u))
      (ρ * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) t :=
    ((Real.hasDerivAt_sin _).comp t hlin).const_mul ρ
  have e : deriv (circlePath ρ) t = (ρ * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)),
      ρ * (Real.cos (2 * Real.pi * t) * (2 * Real.pi))) := (HasDerivAt.prodMk h1 h2).deriv
  rw [e]
  intro h
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have e1 : ρ * (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) = 0 := congrArg Prod.fst h
  have e2 : ρ * (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) = 0 := congrArg Prod.snd h
  have hs : Real.sin (2 * Real.pi * t) = 0 := by
    have := (mul_eq_zero.1 ((mul_eq_zero.1 e1).resolve_left hρ)).resolve_right hpi
    linarith
  have hc : Real.cos (2 * Real.pi * t) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 e2).resolve_left hρ)).resolve_right hpi
  have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hs, hc] at h3
  norm_num at h3

/-- **Loops around a marked point.** In the plane with the origin marked, the circle of radius
`r ≠ 0` around the origin is a loop. -/
def circleLoop (r : ℝ) (hr : r ≠ 0) : MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) {((0 : ℝ), (0 : ℝ))} :=
  planeLoop (circlePath r)
    ((contDiff_circlePath (ρ := fun _ => r) contDiff_const).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t)))
    (periodic_circlePath r) (deriv_circlePath_ne_zero hr) (circlePath_ne_zero hr)

/-- **Example: two circles around the marked origin are homotopic loops**: the circles of the
radii in between are loops which do not meet the origin. -/
theorem homotopic_circleLoop {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    (circleLoop r hr.ne').Homotopic (circleLoop r' hr'.ne') := by
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * r + s * r' ≠ 0 := fun s hs => by
    have h1 : 0 ≤ (1 - s) * r := mul_nonneg (by linarith [hs.2]) hr.le
    have h2 : 0 ≤ s * r' := mul_nonneg hs.1 hr'.le
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0]
      simpa using hr.ne'
    · have : 0 < s * r' := mul_pos h0 hr'
      positivity
  refine homotopic_of_planeLoopFamily _ _ (fun s t => circlePath ((1 - s) * r + s * r') t)
    (contDiff_circlePath (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul contDiff_const)))
    (fun s _ => periodic_circlePath _) (fun s hs => deriv_circlePath_ne_zero (hpos s hs))
    (fun s hs t => circlePath_ne_zero (hpos s hs) t) ?_ ?_
  · show circlePath r = circlePath ((1 - 0) * r + 0 * r')
    simp
  · show circlePath r' = circlePath ((1 - 1) * r + 1 * r')
    simp

/-- A loop is not homotopic to an arc. -/
theorem not_homotopic_of_loop_ne {c d : MarkedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) M} (hc : c.loop = true)
    (hd : d.loop = false) : ¬ c.Homotopic d := fun h => by
  have e := loop_eq_of_homotopic h
  rw [hc, hd] at e
  cases e

end Plane

section CurveLink

open Manifold Fact.Manifold

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The vector space of the closed half-plane has dimension two. -/
theorem fact_finrank_halfPlane : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨by simp⟩

attribute [local instance] fact_finrank_halfPlane

/-- **The arcs are the curves on the interval `[0, 1]`.** In a marked surface the maps of the
interval `[0, 1]`, a manifold with boundary, which are curves in the sense of
`Skein.MarkedSurface.IsCurve`, immersions sending the two end points to marked points and no
other point to a marked point, are exactly the restrictions of the arcs. -/
theorem isCurve_iff_exists_arc (S : MarkedSurface F B) (x : Icc (0 : ℝ) 1 → F) :
    S.IsCurve (𝓡∂ 1) x ↔ ∃ c : MarkedCurve (𝓡∂ 2) F B,
      c.loop = false ∧ ∀ t : Icc (0 : ℝ) 1, c.toFun t = x t := by
  have hdom : MarkedCurve.domain false = Icc (0 : ℝ) 1 := by simp [MarkedCurve.domain]
  have hval : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtypeVal_Icc
  constructor
  · intro h
    refine ⟨mkCurve (loop := false) (toFun := x ∘ projIcc 0 1 zero_le_one)
      (periodic := fun h0 => absurd h0 (by simp)) (eq_projIcc := fun _ t => by simp)
      (contMDiffOn := by rw [hdom]; exact h.2.1.comp_contMDiffOn contMDiffOn_projIcc)
      (mfderivWithin_ne_zero := fun t ht => ?_) (mem_marked := fun _ => ⟨?_, ?_⟩)
      (notMem_marked := fun t ht => ?_), rfl, fun t => ?_⟩
    · rw [hdom] at ht ⊢
      intro h0
      have h1 : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (x ∘ projIcc 0 1 zero_le_one) (Icc (0 : ℝ) 1) t 1 =
          mfderiv (𝓡∂ 1) (𝓡∂ 2) x (⟨t, ht⟩ : Icc (0 : ℝ) 1) 1 :=
        mfderivWithin_comp_projIcc_one (f := x) (w := (⟨t, ht⟩ : Icc (0 : ℝ) 1))
      have h2 : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (x ∘ projIcc 0 1 zero_le_one) (Icc (0 : ℝ) 1) t = 0 :=
        h0
      rw [h2] at h1
      have h3 : (1 : TangentSpace (𝓡∂ 1) (⟨t, ht⟩ : Icc (0 : ℝ) 1)) = 0 :=
        h.2.2.1 ⟨t, ht⟩ (h1.symm.trans (map_zero _).symm)
      have h4 := mfderiv_subtypeVal_Icc_one (⟨t, ht⟩ : Icc (0 : ℝ) 1)
      rw [h3, map_zero] at h4
      exact zero_ne_one (α := ℝ) h4
    · change x (projIcc 0 1 zero_le_one 0) ∈ _
      rw [projIcc_left]
      exact h.2.2.2.1 _ (by rw [boundary_Icc]; exact mem_insert _ _)
    · change x (projIcc 0 1 zero_le_one 1) ∈ _
      rw [projIcc_right]
      exact h.2.2.2.1 _ (by rw [boundary_Icc]; exact mem_insert_of_mem _ rfl)
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := ht.resolve_left (by simp)
      change x (projIcc 0 1 zero_le_one t) ∉ _
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht')]
      exact h.2.2.2.2 _ ((mem_interior_Icc_iff _).2 ht')
    · change x (projIcc 0 1 zero_le_one t) = x t
      rw [projIcc_val]
  · rintro ⟨c, hc, hx⟩
    have hx' : x = fun t : Icc (0 : ℝ) 1 => c.toFun t := funext fun t => (hx t).symm
    rw [hx']
    have hsm : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ c.toFun (Icc (0 : ℝ) 1) := by
      have h := curve_contMDiffOn c
      rwa [hc, hdom] at h
    refine ⟨by simp, hsm.comp_contMDiff hval fun t => t.2, fun t => ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · have h1 : mfderivWithin (𝓡∂ 1) (𝓡∂ 2) (c.toFun ∘ Subtype.val) univ t =
          (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun (Icc (0 : ℝ) 1) (t : ℝ)).comp
            (mfderivWithin (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) univ t) :=
        mfderivWithin_comp t ((hsm t t.2).mdifferentiableWithinAt (by simp))
          ((hval t).mdifferentiableAt (by simp)).mdifferentiableWithinAt (fun w _ => w.2)
          (uniqueMDiffWithinAt_univ _)
      rw [mfderivWithin_univ, mfderivWithin_univ] at h1
      have hne : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun (Icc (0 : ℝ) 1) (t : ℝ) ≠ 0 := by
        have h2 := curve_mfderivWithin_ne_zero c t (by rw [hc, hdom]; exact t.2)
        rwa [hc, hdom] at h2
      have key : ∀ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), L ≠ 0 → Function.Injective L := by
        intro L hL r r' hrr
        have e1 : L 1 ≠ 0 := fun h => hL (ContinuousLinearMap.ext_ring (by simpa using h))
        have e2 : ∀ u : ℝ, L u = u • L 1 := fun u => by rw [← L.map_smul]; simp
        rw [e2 r, e2 r'] at hrr
        exact smul_left_injective ℝ e1 hrr
      have hinj := key (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) c.toFun (Icc (0 : ℝ) 1) (t : ℝ)) hne
      change Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 2) (c.toFun ∘ Subtype.val) t)
      rw [h1]
      exact hinj.comp (injective_mfderiv_subtypeVal_Icc t)
    · rw [boundary_Icc] at ht
      rcases ht with rfl | rfl
      exacts [(curve_mem_marked c hc).1, (curve_mem_marked c hc).2]
    · obtain ⟨h0, h1⟩ := (mem_interior_Icc_iff t).1 ht
      exact curve_notMem_marked c t (Or.inr ⟨h0, h1⟩)

end CurveLink

end

end Skein.HomotopicMulticurvesSanity
