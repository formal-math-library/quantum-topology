import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Schoenflies
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.PlaneCoordinate

/-!
# Simple closed curves of the twice-punctured disc

By the smooth Schoenflies theorem a simple closed curve of the twice-punctured disc bounds a disc
in it, when it has neither puncture inside, or is isotopic to one of the three standard loops,
according to the punctures it has inside.

## Main results

* `Canon.Skein.TwicePuncturedDisc.exists_isIsotopic_standardLoop`: the classification.
-/

noncomputable section

open Set Function Metric Canon.PlaneCurves
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.TwicePuncturedDisc

/-- The loops around the left puncture, around the right one and around both. -/
def standardLoop : Fin 3 → SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc :=
  ![loopLeft, loopRight, loopOuter]

/-- The circle with centre `a` and radius `r`. -/
def roundSet (a : ℂ) (r : ℝ) : Set ℂ := (fun w => a + r • w) '' sphere 0 1

lemma range_affine {u : ℝ → ℂ} (hu : range u = sphere 0 1) (a : ℂ) (r : ℝ) :
    range (fun t => a + r • u t) = roundSet a r := by
  rw [roundSet, ← hu, ← range_comp]; rfl

lemma range_circleMap_two_pi : range (fun t : ℝ => circleMap 0 1 (2 * π * t)) = sphere 0 1 := by
  rw [show (fun t : ℝ => circleMap 0 1 (2 * π * t)) = circleMap 0 1 ∘ (2 * π * ·) from rfl,
    (mul_left_surjective₀ (by positivity : (2 * π : ℝ) ≠ 0)).range_comp, range_circleMap, abs_one]

lemma planeSet_circleCurve (c r : ℝ) (hr : 0 < r) (hb : |c| + r < 4) (h₁ : |2 - c| ≠ r)
    (h₂ : |-2 - c| ≠ r) : planeSet (circleCurve c r hr hb h₁ h₂) = roundSet c r := by
  rw [← range_affine range_circleMap_two_pi]
  refine congrArg range (funext fun t => ?_)
  show Complex.equivRealProdCLM.symm (circlePoint c r t) = _
  apply Complex.ext <;>
    simp [circlePoint, circleMap, Complex.exp_re, Complex.exp_im, Complex.real_smul]

lemma planeSet_standardLoop : planeSet (standardLoop 0) = roundSet (-2) 1 ∧
    planeSet (standardLoop 1) = roundSet 2 1 ∧ planeSet (standardLoop 2) = roundSet 0 (7 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · show planeSet loopLeft = _
    rw [loopLeft, planeSet_circleCurve]; push_cast; rfl
  · show planeSet loopRight = _
    rw [loopRight, planeSet_circleCurve]; push_cast; rfl
  · show planeSet loopOuter = _
    rw [loopOuter, planeSet_circleCurve]; push_cast; rfl

/-- A curve carried to a circle is carried to a concentric one when no puncture is between. -/
lemma IsIsotopicToSet.resize {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc} {a : ℂ}
    {r r' : ℝ} (h : IsIsotopicToSet γ (roundSet a r))
    (hok : ∀ x ∈ uIcc r r', 0 < x ∧ roundSet a x ⊆ planeRegion) :
    IsIsotopicToSet γ (roundSet a r') := by
  set u : ℝ → ℂ := fun t => circleMap 0 1 (2 * π * t)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * r + s * r' ∈ uIcc r r' := fun s hs => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩
  have := h.step (F := fun s t => a + ((1 - s) * r + s * r') • u t)
    (contDiff_const.add ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
      (contDiff_fst.mul contDiff_const)).smul (isLoop_circle.contDiff.comp contDiff_snd)))
    (fun s hs => isLoop_circle.affine a (hok _ (hmem s hs)).1.ne')
    (fun s hs t => (hok _ (hmem s hs)).2
      (range_affine range_circleMap_two_pi a _ ▸ ⟨t, rfl⟩))
    (by simpa using range_affine range_circleMap_two_pi a r)
  rw [← range_affine range_circleMap_two_pi a r']
  simpa [u] using this

/-- A jointly continuous family moves points near `a` little from the place of `a`. -/
lemma eventually_norm_displacement_lt {f : ℝ → ℂ → ℂ} (hf : Continuous (uncurry f)) (a : ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ s ∈ Icc (0 : ℝ) 1, ‖f s (a + w) - f s a‖ < ε := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
  have h : Continuous fun q : ℂ × ℝ => ‖f q.2 (a + q.1) - f q.2 a‖ :=
    ((hf.comp (continuous_snd.prodMk (continuous_const.add continuous_fst))).sub
      (hf.comp (continuous_snd.prodMk continuous_const))).norm
  exact h.continuousAt.eventually_lt continuousAt_const (by simpa using hε)

section Motion

variable {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc} {c u : ℝ → ℂ}
  {T : LinkMotion 𝓘(ℝ, ℂ) ℂ}

lemma discSqueeze_motion_mem {z : ℂ}
    (h : ∀ p, p = punctureCoord ∨ p = -punctureCoord → T.invFun 1 p ≠ z) :
    discSqueeze 1 (T.toFun 1 z) ∈ planeRegion := by
  rw [discSqueeze_one_mem_planeRegion]
  exact ⟨fun e => h _ (.inl rfl) (e ▸ T.left_inv 1 _), fun e => h _ (.inr rfl) (e ▸ T.left_inv 1 _)⟩

/-- The squeezed image of a family of circles of the plane moves a curve by isotopy. -/
lemma IsIsotopicToSet.step_circles (hu : IsLoop u) {a : ℝ → ℂ} {r : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hr : ContDiff ℝ ∞ r) (hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < r s)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∀ p, p = punctureCoord ∨ p = -punctureCoord →
      T.invFun 1 p ≠ a s + r s • u t) {S : Set ℂ} (h : IsIsotopicToSet γ S)
    (h0 : range (fun t => discSqueeze 1 (T.toFun 1 (a 0 + r 0 • u t))) = S) :
    IsIsotopicToSet γ (range fun t => discSqueeze 1 (T.toFun 1 (a 1 + r 1 • u t))) := by
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => a q.1 + r q.1 • u q.2 :=
    (ha.comp contDiff_fst).add ((hr.comp contDiff_fst).smul (hu.contDiff.comp contDiff_snd))
  have hT : ContDiff ℝ ∞ (T.toFun 1) := (T.contMDiff_toFun_apply 1).contDiff
  have hF : ContDiff ℝ ∞ (uncurry fun s t => discSqueeze 1 (T.toFun 1 (a s + r s • u t))) :=
    (contDiff_discSqueeze.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)).comp
      (hT.comp hin)
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, IsLoop fun t => discSqueeze 1 (T.toFun 1 (a s + r s • u t)) :=
    fun s hs => ((hu.affine (a s) (hpos s hs).ne').motion T 1).discSqueeze
      (right_mem_Icc.2 zero_le_one)
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, discSqueeze 1 (T.toFun 1 (a s + r s • u t)) ∈ planeRegion :=
    fun s hs t => discSqueeze_motion_mem (hoff s hs t)
  exact h.step hF hl hm h0

/-- A point is off a circle if its distance from the centre is not the radius. -/
lemma ne_affine {z x a : ℂ} {r : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ = 1) (h : ‖z - a‖ ≠ r) :
    z ≠ a + r • x := fun e =>
  h (by rw [e, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, hx, mul_one])

lemma norm_apply_eq_one (hun : range u = sphere 0 1) (t : ℝ) : ‖u t‖ = 1 := by
  simpa using mem_sphere_zero_iff_norm.1 (hun ▸ mem_range_self t)

/-- With one puncture inside, the curve shrinks to a small circle around it, in the coordinate in
which the curve is the unit circle. -/
lemma isIsotopicToSet_shrink (hu : IsLoop u) (hun : range u = sphere 0 1)
    (hT : ∀ t, T.toFun 1 (u t) = c t) (hγ : range (fun t => discSqueeze 1 (c t)) = planeSet γ)
    {p : ℂ} (hp : p = punctureCoord ∨ p = -punctureCoord) (hin : ‖T.invFun 1 p‖ < 1)
    (hout : 1 < ‖T.invFun 1 (-p)‖) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 - ‖T.invFun 1 p‖) :
    IsIsotopicToSet γ (range fun t => discSqueeze 1 (T.toFun 1 (T.invFun 1 p + δ • u t))) := by
  have hn := norm_apply_eq_one hun
  set a := T.invFun 1 p
  have hcases : ∀ p', (p' = punctureCoord ∨ p' = -punctureCoord) →
      T.invFun 1 p' = a ∨ T.invFun 1 p' = T.invFun 1 (-p) := by
    rintro p' (rfl | rfl) <;> rcases hp with h | h <;> simp [a, h]
  have h1 := (isIsotopicToSet_self γ).step_circles hu (T := T) (a := fun s => s • a)
    (r := fun s => 1 - s * ‖a‖) (contDiff_id.smul contDiff_const)
    (contDiff_const.sub (contDiff_id.mul contDiff_const))
    (fun s hs => by nlinarith [hs.2, norm_nonneg a])
    (fun s hs t p' hp' => ne_affine (by nlinarith [hs.2, norm_nonneg a]) (hn t) fun e => by
      have hsa : ‖s • a‖ = s * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1]
      rcases hcases p' hp' with h | h <;> rw [h] at e
      · rw [show a - s • a = (1 - s) • a by rw [sub_smul, one_smul], norm_smul,
          Real.norm_of_nonneg (sub_nonneg.2 hs.2)] at e
        linarith
      · linarith [norm_le_norm_add_norm_sub' (T.invFun 1 (-p)) (s • a)])
    (by simpa [hT] using hγ)
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 - s) * (1 - ‖a‖) + s * δ := fun s hs => by
    nlinarith [hs.1, hs.2]
  have h2 := h1.step_circles hu (T := T) (a := fun _ => a)
    (r := fun s => (1 - s) * (1 - ‖a‖) + s * δ) contDiff_const
    (((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const))
    hpos
    (fun s hs t p' hp' => ne_affine (hpos s hs).le (hn t) fun e => by
      rcases hcases p' hp' with h | h <;> rw [h] at e
      · rw [sub_self, norm_zero] at e
        linarith [hpos s hs]
      · nlinarith [norm_le_norm_add_norm_sub' (T.invFun 1 (-p)) a, hs.1])
    (by simp)
  simpa using h2

/-- The small circle in that coordinate becomes a small circle in the plane: the images at the
times of the motion, translated to the puncture, form an isotopy. -/
lemma IsIsotopicToSet.follow_motion {S : Set ℂ} (hu : IsLoop u) (hun : range u = sphere 0 1)
    {p : ℂ} (hp : p = punctureCoord ∨ p = -punctureCoord) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖T.toFun s (T.invFun 1 p + δ • u t) - T.toFun s (T.invFun 1 p)‖ < ‖p‖)
    (h : IsIsotopicToSet γ S)
    (h1 : range (fun t => discSqueeze 1 (T.toFun 1 (T.invFun 1 p + δ • u t))) = S) :
    IsIsotopicToSet γ (range fun t => discSqueeze 1 (p + δ • u t)) := by
  have hn := norm_apply_eq_one hun
  set a := T.invFun 1 p
  let G : ℝ → ℝ → ℂ := fun s t => p + (T.toFun s (a + δ • u t) - T.toFun s a)
  have hTs : ContDiff ℝ ∞ (uncurry T.toFun) := by
    have := T.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, a + δ • u q.2) :=
    contDiff_fst.prodMk (contDiff_const.add ((hu.contDiff.comp contDiff_snd).const_smul δ))
  have hG : ContDiff ℝ ∞ (uncurry G) :=
    contDiff_const.add ((hTs.comp hin).sub (hTs.comp (contDiff_fst.prodMk contDiff_const)))
  have hl : ∀ s, IsLoop (G s) := fun s => by
    have e : G s = fun t => (p - T.toFun s a) + (1 : ℝ) • T.toFun s (a + δ • u t) :=
      funext fun t => by simp only [G, one_smul]; ring
    rw [e]
    exact ((hu.affine a hδ.ne').motion T s).affine _ one_ne_zero
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, discSqueeze 1 (G s t) ∈ planeRegion := fun s hs t => by
    have hlt := hsmall t s hs
    have h' : G s t ≠ p := fun e => by
      have e' := Function.LeftInverse.injective (T.left_inv s) (sub_eq_zero.1 (add_eq_left.1 e))
      have hd : ‖δ • u t‖ = 0 := by rw [add_eq_left.1 e', norm_zero]
      rw [norm_smul, Real.norm_of_nonneg hδ.le, hn, mul_one] at hd
      exact hδ.ne' hd
    have h'' : G s t ≠ -p := fun e => by
      rw [show T.toFun s (a + δ • u t) - T.toFun s a = -p - p from eq_sub_of_add_eq' e,
        show -p - p = -((2 : ℝ) • p) by rw [two_smul]; ring, norm_neg, norm_smul] at hlt
      norm_num at hlt
      linarith [norm_nonneg p]
    rw [discSqueeze_one_mem_planeRegion]
    rcases hp with rfl | rfl
    · exact ⟨h', h''⟩
    · exact ⟨by simpa using h'', h'⟩
  have := h.step_back (F := fun s t => discSqueeze 1 (G s t))
    ((contDiff_discSqueeze.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)).comp hG)
    (fun s _ => (hl s).discSqueeze (right_mem_Icc.2 zero_le_one)) hm
    (by simpa [G, T.right_inv, a] using h1)
  simpa [G, T.zero, a] using this

/-- The squeezed small circle becomes a round circle of the disc: the squeezes of all weights,
translated to the puncture, form an isotopy. -/
lemma IsIsotopicToSet.follow_squeeze {S : Set ℂ} (hu : IsLoop u) (hun : range u = sphere 0 1)
    {p : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ‖discSqueeze s (p + δ • u t) - discSqueeze s p‖ < 1)
    (hreg : ∀ z : ℂ, ‖discSqueeze 1 p - z‖ < 2 → z ≠ discSqueeze 1 p → z ∈ planeRegion)
    (h : IsIsotopicToSet γ S) (h1 : range (fun t => discSqueeze 1 (p + δ • u t)) = S) :
    IsIsotopicToSet γ (roundSet (discSqueeze 1 p) (4 * δ)) := by
  have hn := norm_apply_eq_one hun
  let G : ℝ → ℝ → ℂ := fun s t => discSqueeze 1 p + (discSqueeze s (p + δ • u t) - discSqueeze s p)
  have hin : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, p + δ • u q.2) :=
    contDiff_fst.prodMk (contDiff_const.add ((hu.contDiff.comp contDiff_snd).const_smul δ))
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => discSqueeze q.1 (p + δ • u q.2) :=
    contDiff_discSqueeze.comp (f := fun q : ℝ × ℝ => (q.1, p + δ • u q.2)) hin
  have hpair : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, p) := contDiff_fst.prodMk contDiff_const
  have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => discSqueeze q.1 p :=
    contDiff_discSqueeze.comp (f := fun q : ℝ × ℝ => (q.1, p)) hpair
  have hG : ContDiff ℝ ∞ (uncurry G) := (contDiff_const (c := discSqueeze 1 p)).add (hA.sub hB)
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, IsLoop (G s) := fun s hs => by
    have e : G s = fun t =>
        (discSqueeze 1 p - discSqueeze s p) + (1 : ℝ) • discSqueeze s (p + δ • u t) :=
      funext fun t => by simp only [G, one_smul]; ring
    rw [e]
    exact ((hu.affine p hδ.ne').discSqueeze hs).affine _ one_ne_zero
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, G s t ∈ planeRegion := fun s hs t => by
    refine hreg _ ?_ fun e => ?_
    · simp only [G, sub_add_cancel_left, norm_neg]
      linarith [hsmall t s hs]
    · have e' := injective_discSqueeze hs (sub_eq_zero.1 (add_eq_left.1 e))
      have hd : ‖δ • u t‖ = 0 := by rw [add_eq_left.1 e', norm_zero]
      rw [norm_smul, Real.norm_of_nonneg hδ.le, hn, mul_one] at hd
      exact hδ.ne' hd
  have := h.step_back (F := G) hG hl hm (by simpa [G] using h1)
  rw [← range_affine hun]
  simpa [G, discSqueeze_weight_zero, smul_smul, mul_assoc] using this

/-- A curve with one puncture inside is isotopic to the circle around it. -/
lemma isIsotopicToSet_of_one_inside (hu : IsLoop u) (hun : range u = sphere 0 1)
    (hT : ∀ t, T.toFun 1 (u t) = c t) (hγ : range (fun t => discSqueeze 1 (c t)) = planeSet γ)
    {p : ℂ} (hp : p = punctureCoord ∨ p = -punctureCoord) (hin : ‖T.invFun 1 p‖ < 1)
    (hout : 1 < ‖T.invFun 1 (-p)‖) : IsIsotopicToSet γ (roundSet (discSqueeze 1 p) 1) := by
  have hn := norm_apply_eq_one hun
  have hq : discSqueeze 1 p = 2 ∨ discSqueeze 1 p = -2 := by
    rcases hp with rfl | rfl
    · exact .inl discSqueeze_punctureCoord
    · exact .inr (by rw [discSqueeze_neg, discSqueeze_punctureCoord])
  have hreg : ∀ z : ℂ, ‖discSqueeze 1 p - z‖ < 2 → z ≠ discSqueeze 1 p → z ∈ planeRegion :=
      fun z hz hne => by
    rw [mem_planeRegion]
    rcases hq with h | h <;> rw [h] at hz hne <;> refine ⟨?_, ?_, ?_⟩ <;>
      first
      | exact hne
      | (rintro rfl; norm_num at hz)
      | (have h2 := norm_le_norm_add_norm_sub' z (discSqueeze 1 p)
         rw [h, norm_sub_rev] at h2
         norm_num at h2
         linarith)
  have hp0 : p ≠ 0 := fun e => by rw [e, neg_zero] at hout; rw [e] at hin; linarith
  have hTc : Continuous (uncurry T.toFun) := T.contMDiff_toFun.continuous
  obtain ⟨η, hη, hsmall⟩ := Metric.eventually_nhds_iff.1
    ((eventually_norm_displacement_lt hTc (T.invFun 1 p) (norm_pos_iff.2 hp0)).and
      (eventually_norm_displacement_lt (f := discSqueeze) contDiff_discSqueeze.continuous p
        one_pos))
  set δ := min (η / 2) (min (1 - ‖T.invFun 1 p‖) (1 / 8))
  have hδ0 : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hδ8 : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hsm := fun t => hsmall (y := δ • u t) (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hδ0.le, hn, mul_one]
    linarith [min_le_left (η / 2) (min (1 - ‖T.invFun 1 p‖) (1 / 8))])
  have h4 := (((isIsotopicToSet_shrink hu hun hT hγ hp hin hout hδ0
    ((min_le_right _ _).trans (min_le_left _ _))).follow_motion hu hun hp hδ0
      (fun t => (hsm t).1) rfl).follow_squeeze hu hun hδ0 (fun t => (hsm t).2) hreg rfl)
  refine h4.resize fun x hx => ?_
  rw [uIcc_of_le (by linarith)] at hx
  refine ⟨by linarith [hx.1], ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hw' : ‖x • w‖ = x := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one,
      Real.norm_of_nonneg (by linarith [hx.1])]
  refine hreg _ (by rw [sub_add_cancel_left, norm_neg, hw']; linarith [hx.2]) fun e => ?_
  rw [add_eq_left.1 e, norm_zero] at hw'
  linarith [hx.1]

/-- A curve with both punctures inside is isotopic to the outer loop. -/
lemma isIsotopicToSet_of_both_inside (hu : IsLoop u) (hun : range u = sphere 0 1)
    (hK : ∃ K, IsCompact K ∧ ∀ τ, ∀ x ∉ K, T.toFun τ x = x)
    (hT : ∀ t, T.toFun 1 (u t) = c t) (hγ : range (fun t => discSqueeze 1 (c t)) = planeSet γ)
    (h₁ : ‖T.invFun 1 punctureCoord‖ < 1) (h₂ : ‖T.invFun 1 (-punctureCoord)‖ < 1) :
    IsIsotopicToSet γ (roundSet 0 (7 / 2)) := by
  obtain ⟨K, hKc, hfix⟩ := hK
  obtain ⟨M, hM⟩ := hKc.isBounded.exists_norm_le
  set R := max M 1 + 1
  have hR : 1 ≤ R := by linarith [le_max_right M 1]
  have hn : ∀ t, ‖u t‖ = 1 := fun t => by
    simpa using mem_sphere_zero_iff_norm.1 (hun ▸ mem_range_self t)
  have h1 := (isIsotopicToSet_self γ).step_circles hu (T := T) (a := fun _ => 0)
    (r := fun s => (1 - s) + s * R) contDiff_const
    ((contDiff_const.sub contDiff_id).add (contDiff_id.mul contDiff_const))
    (fun s hs => by nlinarith [hs.1])
    (fun s hs t p' hp' e => by
      have hr : 1 ≤ (1 - s) + s * R := by nlinarith [hs.1]
      have he : ‖T.invFun 1 p'‖ = (1 - s) + s * R := by
        rw [e, zero_add, norm_smul, hn, mul_one, Real.norm_of_nonneg (by linarith)]
      rcases hp' with rfl | rfl <;> linarith)
    (by simpa [hT] using hγ)
  have hρ : 2 < 4 * R / √(1 + R ^ 2) ∧ 4 * R / √(1 + R ^ 2) < 4 := by
    have hs : 0 < √(1 + R ^ 2) := Real.sqrt_pos.2 (by positivity)
    rw [lt_div_iff₀ hs, div_lt_iff₀ hs]
    constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 + R ^ 2 by positivity)]
  refine IsIsotopicToSet.resize (r := 4 * R / √(1 + R ^ 2)) ?_ fun x hx => ?_
  · convert h1 using 1
    rw [← range_affine hun]
    refine congrArg range (funext fun t => ?_)
    have hout : R • u t ∉ K := fun hm => by
      have := hM _ hm
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by linarith)] at this
      linarith [le_max_left M 1]
    simp only [zero_add, sub_self, one_mul]
    rw [hfix 1 _ hout, discSqueeze_one_smul (hn t)]
  · have hx' : 2 < x ∧ x < 4 := by
      rcases mem_uIcc.1 hx with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> linarith [hρ.1, hρ.2]
    refine ⟨by linarith, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw' : ‖(0 : ℂ) + x • w‖ = x := by
      rw [zero_add, norm_smul, mem_sphere_zero_iff_norm.1 hw, mul_one,
        Real.norm_of_nonneg (by linarith)]
    exact mem_planeRegion.2 ⟨by linarith,
      fun e => by simp only [e] at hw'; norm_num at hw'; linarith,
      fun e => by simp only [e] at hw'; norm_num at hw'; linarith⟩

/-- A curve with no puncture inside bounds a disc. -/
lemma boundsDisc_of_none_inside (hun : range u = sphere 0 1)
    (hT : ∀ t, T.toFun 1 (u t) = c t) (hγ : range (fun t => discSqueeze 1 (c t)) = planeSet γ)
    (h₁ : 1 < ‖T.invFun 1 punctureCoord‖) (h₂ : 1 < ‖T.invFun 1 (-punctureCoord)‖) :
    γ.BoundsDisc := by
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, discSqueeze 1 (T.toFun 1 z) ∈ planeRegion :=
      fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    exact discSqueeze_motion_mem (by rintro p (rfl | rfl) rfl <;> linarith)
  let f : closedBall (0 : ℂ) 1 → twicePuncturedDisc := fun z =>
    ⟨Complex.equivRealProdCLM (discSqueeze 1 (T.toFun 1 z)), hmem z z.2⟩
  have hfc : Continuous f := Continuous.subtype_mk (Complex.equivRealProdCLM.continuous.comp
    (contDiff_discSqueeze.continuous.comp (continuous_const.prodMk
      ((T.contMDiff_toFun_apply 1).continuous.comp continuous_subtype_val)))) _
  have hfi : Injective f := fun x y e => Subtype.ext (Function.LeftInverse.injective (T.left_inv 1)
    (injective_discSqueeze (right_mem_Icc.2 zero_le_one)
      (Complex.equivRealProdCLM.injective (congrArg Subtype.val e))))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ⟨f, (hfc.isClosedEmbedding hfi).isEmbedding, ?_⟩
  refine image_injective.2 (Complex.equivRealProdCLM.symm.injective.comp Subtype.val_injective) ?_
  rw [SimpleClosedCurve.range, ← range_comp]
  refine Eq.trans ?_ hγ
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ : (z : ℂ) ∈ range u := by rw [hun]; simpa using hz
    refine ⟨t, ?_⟩
    show discSqueeze 1 (c t) = _
    rw [← hT t, ht]
    exact (Complex.equivRealProdCLM.symm_apply_apply _).symm
  · rintro ⟨t, rfl⟩
    have ht : ‖u t‖ = 1 := by simpa using mem_sphere_zero_iff_norm.1 (hun ▸ mem_range_self t)
    refine ⟨_, ⟨⟨u t, by simp [ht]⟩, ht, rfl⟩, ?_⟩
    refine (Complex.equivRealProdCLM.symm_apply_apply _).trans ?_
    show discSqueeze 1 (T.toFun 1 (u t)) = _
    rw [hT t]

end Motion

/-- **Curves of the twice-punctured disc.** A simple closed curve that bounds no disc is isotopic
to one of the three standard loops. -/
theorem exists_isIsotopic_standardLoop (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc)
    (h : ¬γ.BoundsDisc) : ∃ i, γ.IsIsotopic (standardLoop i) := by
  obtain ⟨c, hc, hcm, hcγ⟩ := exists_planeLoop γ
  obtain ⟨T, hK, u, hu, hun, hT⟩ : ∃ T : LinkMotion 𝓘(ℝ, ℂ) ℂ,
      (∃ K, IsCompact K ∧ ∀ τ, ∀ x ∉ K, T.toFun τ x = x) ∧ ∃ u : ℝ → ℂ, IsLoop u ∧
        range u = sphere 0 1 ∧ ∀ t, T.toFun 1 (u t) = c t := by
    obtain ⟨T, hK, hT | hT⟩ := hc.exists_motion_circle
    · exact ⟨T, hK, _, isLoop_circle, range_circleMap_two_pi, hT⟩
    · refine ⟨T, hK, fun t => circleMap 0 1 (-(2 * π * t)), ?_, ?_, hT⟩
      · have hl := hc.motion T.symm 1
        rwa [show (fun t => T.symm.toFun 1 (c t)) = fun t : ℝ => circleMap 0 1 (-(2 * π * t)) from
          funext fun t => by rw [← hT t]; exact T.left_inv 1 _] at hl
      · rw [show (fun t : ℝ => circleMap 0 1 (-(2 * π * t))) =
          (fun t : ℝ => circleMap 0 1 (2 * π * t)) ∘ Neg.neg from funext fun t => by simp,
          neg_surjective.range_comp, range_circleMap_two_pi]
  have hne : ∀ p, p = punctureCoord ∨ p = -punctureCoord → ‖T.invFun 1 p‖ ≠ 1 := fun p hp e => by
    obtain ⟨t, ht⟩ : T.invFun 1 p ∈ range u := by rw [hun]; simpa using e
    have hm := discSqueeze_one_mem_planeRegion.1 (hcm t)
    rw [← hT t, ht, T.right_inv] at hm
    rcases hp with rfl | rfl
    exacts [hm.1 rfl, hm.2 rfl]
  obtain ⟨h0, h1, h2⟩ := planeSet_standardLoop
  rcases (hne _ (.inl rfl)).lt_or_gt with ha | ha <;>
    rcases (hne _ (.inr rfl)).lt_or_gt with hb | hb
  · exact ⟨2, IsIsotopicToSet.isIsotopic
      (h2 ▸ isIsotopicToSet_of_both_inside hu hun hK hT hcγ ha hb)⟩
  · refine ⟨1, IsIsotopicToSet.isIsotopic ?_⟩
    rw [h1, ← discSqueeze_punctureCoord]
    exact isIsotopicToSet_of_one_inside hu hun hT hcγ (.inl rfl) ha hb
  · refine ⟨0, IsIsotopicToSet.isIsotopic ?_⟩
    rw [h0, ← discSqueeze_punctureCoord, ← discSqueeze_neg]
    exact isIsotopicToSet_of_one_inside hu hun hT hcγ (.inr rfl) hb (by rwa [neg_neg])
  · exact absurd (boundsDisc_of_none_inside hun hT hcγ ha hb) h

end Canon.Skein.TwicePuncturedDisc

end
