/-
Thin motions which exchange two points of the real axis, and the half twists they end at.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockGap
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.MotionCriterion
import Canon.Lemmas.Manifold.GermExtension

/-!
# Thin exchanges of two neighbours

Inside any neighbourhood of the segment between two real numbers a supported family exchanges
them, the left one below the axis, and is a translation near each.  A motion of the standard
places in the chart opposite the gap which exchanges two neighbours in this way, with frames
which never point downward, ends at a diffeomorphism isotopic to the half twist.

## Main results

* `FarTopology.ConformalBlocks.BlockModel.exists_thinSwap`: the family.
* `FarTopology.ConformalBlocks.BlockModel.exists_isotopic_halfTurn_of_frames`: the criterion.
-/

open scoped Manifold ContDiff Topology
open Filter Set BordismB BordismB.MarkedSurface
open FarTopology.ConformalBlocks.PlanarMotion

noncomputable section

namespace FarTopology.ConformalBlocks.BlockModel

/-- **A motion which exchanges two neighbours like a half twist ends at one isotopic to it**: the
left one stays weakly below the axis, the right one weakly above, the others stay where they are
and no upward frame ever points downward. -/
theorem exists_isotopic_halfTurn_of_frames {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j : Fin n)
    (hj : (j : ℕ) + 1 < n) {G : ℝ → ℂ → ℂ} (hG : IsPlaneFamily G) (hG0 : ∀ z, G 0 z = z)
    (hframe : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ l : Fin n,
      fderiv ℝ (G τ) (gapCoord n l : ℂ) Complex.I * -Complex.I ∈ Complex.slitPlane)
    (hup : ∀ l : Fin n, ∃ c : ℝ, 0 < c ∧
      fderiv ℝ (G 1) (gapCoord n l : ℂ) Complex.I = c • Complex.I)
    (hrest : ∀ τ l, l ≠ j → l ≠ j + 1 → G τ (gapCoord n l) = gapCoord n l)
    (hleft : ∀ t, (G t (gapCoord n j)).im ≤ 0)
    (hright : ∀ t, 0 ≤ (G t (gapCoord n (j + 1))).im)
    (hend : ∀ l, G 1 (gapCoord n l) = gapCoord n (_root_.Equiv.swap j (j + 1) l)) :
    ∃ φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n),
      GapExtends φ (G 1) ∧ Morphism.Isotopic φ (halfTurn n hn j) := by
  obtain ⟨F, a, hF, ha, hFrest, hFl, hFr, hFend, hFext⟩ := exists_halfMotion_gap hn j hj
  set x : Fin n → ℂ := fun l => (gapCoord n l : ℂ) with hx
  set σ := _root_.Equiv.swap j (j + 1)
  obtain ⟨b, hGm⟩ := exists_isMotion x hG hG0
  -- at the end no ray has turned
  have hexp : ∀ l, Complex.exp ((b l 1 : ℂ) * Complex.I) = 1 := fun l => by
    obtain ⟨-, c, hc, hd⟩ := hGm.carries 1 l
    obtain ⟨c', hc', hd'⟩ := hup l
    have e : (c : ℂ) * Complex.exp ((b l 1 : ℂ) * Complex.I) = (c' : ℂ) := by
      have h := hd.symm.trans hd'
      rw [Complex.real_smul, Complex.real_smul, ← mul_assoc] at h
      exact mul_right_cancel₀ Complex.I_ne_zero h
    have hn' := congrArg norm e
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc, abs_of_pos hc'] at hn'
    rw [hn'] at e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc'.ne') (e.trans (mul_one _).symm)
  have hb : ∀ l, b l 1 = 0 := fun l =>
    hGm.angle_one_eq l (φ := fun _ => 0) continuous_const rfl
      (fun τ hτ => by simpa using hframe τ hτ l) (by simpa using hexp l)
  obtain ⟨φ, hφ⟩ := exists_gapExtends hGm σ hend hexp
  have hxi : Function.Injective x := fun p q h =>
    (strictMono_gapCoord n).injective (Complex.ofReal_injective h)
  let H : Fin n → ℝ × ℝ → ℂ := fun l p => (1 - p.1) • G p.2 (x l) + p.1 • F p.2 (x l)
  have hone : ∀ (s : ℝ) (z : ℂ), (1 - s) • z + s • z = z := fun s z => by
    rw [← add_smul, sub_add_cancel, one_smul]
  have hH : ∀ l, Continuous (H l) := fun l =>
    ((continuous_const.sub continuous_fst).smul
      (hG.contDiff.continuous.comp (continuous_snd.prodMk continuous_const))).add
      (continuous_fst.smul
        (hF.contDiff.continuous.comp (continuous_snd.prodMk continuous_const)))
  have hinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Function.Injective fun l => H l p := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    rcases hs.1.eq_or_lt with rfl | hs0
    · intro p q h
      simp only [H, sub_zero, one_smul, zero_smul, add_zero] at h
      exact hxi (hG.injective t h)
    rcases ht.1.eq_or_lt with rfl | h0
    · intro p q h
      simp only [H, hG0, hF.apply_zero, hone] at h
      exact hxi h
    rcases ht.2.eq_or_lt with rfl | h1
    · intro p q h
      simp only [H, hx, hend, hFend, hone] at h
      exact σ.injective (hxi h)
    have him : ∀ l, (H l (s, t)).im = (1 - s) * (G t (x l)).im + s * (F t (x l)).im := fun l => by
      simp [H]
    have hneg : (H j (s, t)).im < 0 := by
      rw [him]
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) (hleft t)
      have := mul_neg_of_pos_of_neg hs0 (hFl t ⟨h0, h1⟩)
      simp only [hx]
      linarith
    have hpos : 0 < (H (j + 1) (s, t)).im := by
      rw [him]
      have := mul_nonneg (sub_nonneg.2 hs.2) (hright t)
      have := mul_pos hs0 (hFr t ⟨h0, h1⟩)
      simp only [hx]
      linarith
    have hreal : ∀ l, l ≠ j → l ≠ j + 1 → H l (s, t) = x l := fun l h₁ h₂ => by
      simp only [H, hx, hrest t l h₁ h₂, hFrest t l h₁ h₂, hone]
    intro p q h
    simp only at h
    have hi := congrArg Complex.im h
    by_cases hp : p = j
    · subst hp
      by_cases hq : q = p + 1
      · subst hq; linarith
      · by_contra hq'
        rw [hreal q (Ne.symm hq') hq] at hi
        simp [hx] at hi
        linarith
    by_cases hp' : p = j + 1
    · subst hp'
      by_cases hq : q = j
      · subst hq; linarith
      · by_contra hq'
        rw [hreal q hq (Ne.symm hq')] at hi
        simp [hx] at hi
        linarith
    rw [hreal p hp hp'] at h hi
    by_cases hq : q = j
    · subst hq; simp [hx] at hi; linarith
    by_cases hq' : q = j + 1
    · subst hq'; simp [hx] at hi; linarith
    rw [hreal q hq hq'] at h
    exact hxi h
  obtain ⟨g, g', j1, j2, j3⟩ := exists_joined_of_homotopic hGm hF
    (fun l => (hFend l).trans (hend l).symm) (fun l => (ha l).trans (hb l).symm) H hH hinj
    (fun l t _ => by simp [H]) (fun l t _ => by simp [H])
    (fun l s _ => by simp only [H, hG0, hF.apply_zero, hone])
    (fun l s _ => by simp only [H, hx, hend, hFend, hone])
  obtain ⟨ψ, hψ, i1⟩ := exists_isotopic_of_gapJoined σ hend hexp j1 hφ
  obtain ⟨ψ', hψ', i2⟩ := exists_isotopic_of_gapJoined σ hend hexp j2 hψ
  obtain ⟨ψ'', hψ'', i3⟩ := exists_isotopic_of_gapJoined σ hend hexp j3 hFext
  rw [← hψ'.unique hψ''] at i3
  exact ⟨φ, hφ, i1.trans (i2.trans i3.symm)⟩

/-- **A thin exchange of two real numbers**: a family supported in a given neighbourhood of the
segment between them which exchanges them, the left one below the axis, and is a translation
near each. -/
theorem exists_thinSwap {x y : ℝ} (hxy : x < y) {O : Set ℂ} (hO : IsOpen O)
    (hseg : ∀ t ∈ Icc x y, (t : ℂ) ∈ O) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily O Θ ∧
      (∀ τ, (Θ τ x).im ≤ 0 ∧ 0 ≤ (Θ τ y).im) ∧ Θ 1 (x : ℂ) = (y : ℂ) ∧ Θ 1 (y : ℂ) = (x : ℂ) ∧
      ∀ τ, HasFDerivAt (Θ τ) (ContinuousLinearMap.id ℝ ℂ) (x : ℂ) ∧
        HasFDerivAt (Θ τ) (ContinuousLinearMap.id ℝ ℂ) (y : ℂ) := by
  classical
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_Icc (a := x) (b := y)).image
    Complex.continuous_ofReal).exists_thickening_subset_open hO (by
      rintro _ ⟨t, ht, rfl⟩
      exact hseg t ht)
  have hnear : ∀ (t : ℝ), t ∈ Icc x y → ∀ h : ℝ, |h| < δ → (t : ℂ) + h * Complex.I ∈ O :=
    fun t ht h hh => hsub (Metric.mem_thickening_iff.2 ⟨(t : ℂ), mem_image_of_mem _ ht, by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
      simpa using hh⟩)
  set mid : ℝ := (x + y) / 2 with hmid
  set W : Set ℂ := {z | z.re ≠ mid}
  have hW : IsOpen W := isOpen_ne_fun Complex.continuous_re continuous_const
  -- the displacement of the left number
  let e : ℝ → ℂ := fun s =>
    ((s * (y - x) : ℝ) : ℂ) + ((-(δ / 2 * (s * (1 - s))) : ℝ) : ℂ) * Complex.I
  have he : ContDiff ℝ ∞ e :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id))).neg).mul
          contDiff_const)
  let f : ℝ → ℂ → ℂ := fun s z => if z.re < mid then z + e s else z - e s
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ W) := by
    rintro ⟨s, z⟩ ⟨-, hz⟩
    refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_gt_of_ne hz with h | h
    · refine ((contDiffAt_snd.add (he.comp contDiff_fst).contDiffAt)).congr_of_eventuallyEq ?_
      filter_upwards [(Complex.continuous_re.comp continuous_snd).continuousAt.eventually
        (gt_mem_nhds h)] with q hq
      simp only [Function.uncurry, f]
      rw [if_pos (show q.2.re < mid from hq)]
      rfl
    · refine ((contDiffAt_snd.sub (he.comp contDiff_fst).contDiffAt)).congr_of_eventuallyEq ?_
      filter_upwards [(Complex.continuous_re.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds h)] with q hq
      simp only [Function.uncurry, f]
      rw [if_neg (not_lt.2 (le_of_lt (show mid < q.2.re from hq)))]
      rfl
  have hx' : (x : ℂ).re < mid := by rw [Complex.ofReal_re, hmid]; linarith
  have hy' : mid < (y : ℂ).re := by rw [Complex.ofReal_re, hmid]; linarith
  have hfx : ∀ s, f s x = (x : ℂ) + e s := fun s => if_pos hx'
  have hfy : ∀ s, f s y = (y : ℂ) - e s := fun s => if_neg (not_lt.2 hy'.le)
  have hdx : ∀ s, HasFDerivAt (f s) (ContinuousLinearMap.id ℝ ℂ) (x : ℂ) := fun s => by
    refine ((hasFDerivAt_id (x : ℂ)).add_const (e s)).congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hx')] with z hz
    simp only [f]
    rw [if_pos hz]
    rfl
  have hdy : ∀ s, HasFDerivAt (f s) (ContinuousLinearMap.id ℝ ℂ) (y : ℂ) := fun s => by
    refine ((hasFDerivAt_id (y : ℂ)).sub_const (e s)).congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hy')] with z hz
    simp only [f]
    rw [if_neg (not_lt.2 (le_of_lt hz))]
    rfl
  have hexr : ∀ s, ((x : ℂ) + e s).re = x + s * (y - x) ∧ ((y : ℂ) - e s).re = y - s * (y - x) ∧
      ((x : ℂ) + e s).im = -(δ / 2 * (s * (1 - s))) ∧
      ((y : ℂ) - e s).im = δ / 2 * (s * (1 - s)) := fun s => by simp [e]
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ0, hτ1, hτI, hev⟩ :=
    Manifold.exists_supportedFamily_extending_keeping
      (K := ({(x : ℂ), (y : ℂ)} : Set ℂ)) (Set.toFinite _).isCompact hW
      (by
        rintro z (rfl | rfl)
        exacts [ne_of_lt hx', ne_of_gt hy'])
      hf
      (fun z hz => by
        simp only [f, e]
        split_ifs <;> simp)
      hO isOpen_empty (fun s z hz => hz.1.elim)
      (fun s hs => by
        rintro z (rfl | rfl) w (rfl | rfl) h
        · rfl
        · exfalso
          rw [hfx, hfy] at h
          have h1 := congrArg Complex.re h
          have h2 := congrArg Complex.im h
          rw [(hexr s).1, (hexr s).2.1] at h1
          rw [(hexr s).2.2.1, (hexr s).2.2.2] at h2
          have hs' : s * (1 - s) = 0 := by
            have : δ / 2 * (s * (1 - s)) = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_left (by positivity)
          rcases mul_eq_zero.1 hs' with h3 | h3
          · subst h3; linarith
          · obtain rfl : s = 1 := by linarith
            linarith
        · exfalso
          rw [hfx, hfy] at h
          have h1 := congrArg Complex.re h
          have h2 := congrArg Complex.im h
          rw [(hexr s).1, (hexr s).2.1] at h1
          rw [(hexr s).2.2.1, (hexr s).2.2.2] at h2
          have hs' : s * (1 - s) = 0 := by
            have : δ / 2 * (s * (1 - s)) = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_left (by positivity)
          rcases mul_eq_zero.1 hs' with h3 | h3
          · subst h3; linarith
          · obtain rfl : s = 1 := by linarith
            linarith
        · rfl)
      (fun s hs z hz => by
        rcases hz with rfl | rfl
        · rw [(hdx s).fderiv]; exact Function.bijective_id
        · rw [(hdy s).fderiv]; exact Function.bijective_id)
      (fun s hs z hz => by
        left
        have hm : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
        have hm0 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.2 hs.2)
        have hab : |δ / 2 * (s * (1 - s))| < δ := by
          rw [abs_of_nonneg (by positivity)]
          nlinarith
        rcases hz with rfl | rfl
        · rw [hfx]
          have h : (x : ℂ) + e s = ((x + s * (y - x) : ℝ) : ℂ) +
              ((-(δ / 2 * (s * (1 - s))) : ℝ) : ℂ) * Complex.I :=
            Complex.ext (by simp [e]) (by simp [e])
          rw [h]
          exact hnear _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ _ (by rwa [abs_neg])
        · rw [hfy]
          have h : (y : ℂ) - e s = ((y - s * (y - x) : ℝ) : ℂ) +
              ((δ / 2 * (s * (1 - s)) : ℝ) : ℂ) * Complex.I :=
            Complex.ext (by simp [e]) (by simp [e])
          rw [h]
          exact hnear _ ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩ _ hab)
  rw [eventually_nhdsSet_iff_forall] at hev
  have hxe := hev _ (Or.inl rfl : (x : ℂ) ∈ ({(x : ℂ), (y : ℂ)} : Set ℂ))
  have hye := hev _ (Or.inr rfl : (y : ℂ) ∈ ({(x : ℂ), (y : ℂ)} : Set ℂ))
  have hpos : ∀ t, 0 ≤ δ / 2 * (τ t * (1 - τ t)) := fun t =>
    mul_nonneg (by positivity) (mul_nonneg (hτI t).1 (sub_nonneg.2 (hτI t).2))
  refine ⟨Θ, hΘ, fun t => ?_, ?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [hxe.self_of_nhds t, hye.self_of_nhds t, hfx, hfy, (hexr _).2.2.1, (hexr _).2.2.2]
    exact ⟨neg_nonpos.2 (hpos t), hpos t⟩
  · rw [hxe.self_of_nhds 1, hfx, hτ1]
    simp [e]
  · rw [hye.self_of_nhds 1, hfy, hτ1]
    simp [e]
  · exact (hdx (τ t)).congr_of_eventuallyEq (hxe.mono fun w hw => hw t)
  · exact (hdy (τ t)).congr_of_eventuallyEq (hye.mono fun w hw => hw t)

end FarTopology.ConformalBlocks.BlockModel

end
