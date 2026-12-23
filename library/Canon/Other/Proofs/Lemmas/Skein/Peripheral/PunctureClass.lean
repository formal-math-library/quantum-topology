import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.DiscTurns
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.FlatLiftMultiple
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.HalfPlanePath
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.SharedArc

/-!
# All loops around a puncture have one class

A loop around a puncture shares an arc with a loop which is a radial graph over a circle in a
puncture chart, and the rest of the two loops are homotopic relative to the ends in the punctured
disc off that arc. So at a parameter `A` with `(-A) ^ N = 1` for an odd `N`, all loops around one
puncture have the same class in the skein algebra.
-/

noncomputable section

open Set Function Filter Topology Metric Complex
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.Skein

open SimpleClosedCurve (unitCircle)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [BoundarylessManifold I S] {U : TopologicalSpace.Opens S} {v : S}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] [BoundarylessManifold I S] in
/-- A continuous logarithm along a closed curve in the circle which is injective up to its period
changes by `±2π i` in a period, and by less over a part of one. -/
lemma exists_sign_of_log_circle {W : ℝ → ℂ} (hper : Periodic W 1) (hnorm : ∀ t, ‖W t‖ = 1)
    (hinj : ∀ s t, W s = W t → ∃ n : ℤ, t = s + n) {L : ℝ → ℂ} (hL : Continuous L)
    (he : ∀ t, exp (L t) = W t) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ (∀ t, L (t + 1) = L t + d * (2 * Real.pi * Complex.I)) ∧
      ∀ a b, a < b → b < a + 1 →
        0 < d * ((L b).im - (L a).im) ∧ d * ((L b).im - (L a).im) < 2 * Real.pi := by
  have hre : ∀ t, (L t).re = 0 := fun t => by
    have h1 := hnorm t
    rwa [← he, Complex.norm_exp, Real.exp_eq_one_iff] at h1
  obtain ⟨d, hd⟩ := exp_eq_exp_iff_exists_int.1 (show exp (L (0 + 1)) = exp (L 0) by
    rw [he, he]; exact hper 0)
  have hshift : EqOn (fun t => L (t + 1)) (fun t => L t + d * (2 * Real.pi * Complex.I)) univ := by
    refine eqOn_of_isPreconnected isPreconnected_univ (hL.comp (by fun_prop)).continuousOn
      (hL.add continuous_const).continuousOn (fun t _ => ?_) (mem_univ (0 : ℝ)) hd
    rw [he, exp_add, he, exp_int_mul_two_pi_mul_I, mul_one]
    exact hper t
  have hθinj : ∀ s t, (∃ k : ℤ, (L t).im = (L s).im + k * (2 * Real.pi)) →
      ∃ n : ℤ, t = s + n := by
    rintro s t ⟨k, hk⟩
    refine hinj s t ?_
    rw [← he, ← he, eq_comm, exp_eq_exp_iff_exists_int]
    exact ⟨k, Complex.ext (by simp [hre]) (by simp [hk])⟩
  obtain ⟨hd1, hmid⟩ := exists_sign_of_injective_mod (θ := fun t => (L t).im)
    (continuous_im.comp hL) hθinj (d := d) fun t => by
      show (L (t + 1)).im = _
      rw [show L (t + 1) = _ from hshift (mem_univ t)]
      simp
  exact ⟨d, hd1, fun t => hshift (mem_univ t), hmid⟩

variable {γ : SimpleClosedCurve I U}

/-- A loop bounding a punctured disc has, up to the framing, the class of a round loop of some
puncture chart. -/
theorem exists_loop_isFramingMultiple (hE : Module.finrank ℝ E = 2) (o : ManifoldOrientation I U)
    (R : Type*) [CommRing R] (A : Rˣ) (hγ : γ.IsPeripheralAt v) :
    ∃ (e : ℂ → S) (he : IsPunctureChart I U e v),
      IsFramingMultiple (thickeningOrientation o) R A (SkeinModule.mk _ _ _ γ.flatLift)
        (SkeinModule.mk _ _ _ (he.loop one_pos).flatLift) := by
  classical
  obtain ⟨f, g, hD⟩ := exists_isPuncturedDisc hE hγ
  obtain ⟨γ₁, ε, e, hγ₁, hε, hε2, he, haxis, hlt, hle⟩ := hD.exists_tangentPunctureChart hE
  obtain ⟨ρ, a, ha, ha4, hρ, hρper, hρlow, hρon, hρoff⟩ := exists_tangentRadius
  obtain ⟨κ, hκ, hκ1, hκa⟩ := exists_isParameterChange_slowParameter hε (hε2.trans (by norm_num))
  obtain ⟨δ, hδ, hδiso⟩ := he.exists_radialLoop (ContinuousLinearEquiv.refl ℝ ℂ) hρ hρper
    (fun t => lt_of_lt_of_le one_half_pos (hρlow t)) one_pos
  replace hδ : ∀ t, (δ t : S) = e (ρ t • unitCircle t) := hδ
  set γ₂ := γ₁.reparam κ hκ with hγ₂
  have hrange : γ₂.range = γ.range := (γ₁.range_reparam hκ).trans hγ₁
  refine ⟨e, he, ?_⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic
      (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq hrange.symm),
    ← SkeinModule.mk_eq_mk_of_isIsotopic hδiso.flatLift]
  have hre : ∀ t, (ρ t • unitCircle t).re = ρ t * Real.cos (2 * Real.pi * t) := fun t => by
    simp [unitCircle, Complex.exp_re]
  have hre1 : ∀ t, (ρ t • unitCircle t).re ≤ 1 := fun t => by
    rw [hre]
    have hper : ρ (t - round t) = ρ t := by simpa using hρper.sub_int_mul_eq (x := t) (round t)
    have hcos : Real.cos (2 * Real.pi * (t - round t)) = Real.cos (2 * Real.pi * t) := by
      rw [mul_sub, mul_comm (2 * Real.pi) ((round t : ℤ) : ℝ), Real.cos_sub_int_mul_two_pi]
    rw [← hper, ← hcos]
    set u := t - round t
    rcases le_or_gt |u| a with h | h
    · exact (hρon u (abs_le.1 h)).le
    · have hu : |u| ≤ 1 / 2 := abs_sub_round t
      rcases lt_abs.1 h with h' | h'
      · exact (hρoff u ⟨h', by linarith [le_abs_self u]⟩).le
      · have hmem : u + 1 ∈ Ioo a (1 - a) := ⟨by linarith [neg_abs_le u], by linarith⟩
        have h1 := (hρoff _ hmem).le
        rwa [hρper, mul_add, mul_one, Real.cos_add_two_pi] at h1
  have hsame : ∀ t ∈ Icc (-a) a, δ t = γ₂ t := fun t ht => Subtype.ext (by
    rw [hδ]
    show e (ρ t • unitCircle t) = (γ₁ (κ t) : S)
    rw [hκa t (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩), ← haxis]
    congr 1
    have hc : Real.cos (2 * Real.pi * t) ≠ 0 := fun h0 => by
      have := hρon t ht
      simp [h0] at this
    have hval : ρ t = 1 / Real.cos (2 * Real.pi * t) := by
      rw [eq_div_iff hc]; exact hρon t ht
    have hu : unitCircle t = exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
      simp [unitCircle]
    refine Complex.ext ((hre t).trans ?_) ?_
    · simp only [hρon t ht, add_re, one_re, mul_re, ofReal_re, ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    · simp only [Complex.smul_im, smul_eq_mul, hu, exp_ofReal_mul_I_im, hval, add_im, one_im,
        mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im, Real.tan_eq_sin_div_cos]
      ring)
  -- the coordinates of the two loops in the disc
  set W₀ : ℝ → ℂ := fun t => g (γ₂ t) with hW₀
  set W₁ : ℝ → ℂ := fun t => g (δ t) with hW₁
  have h0D : ∀ t, ∃ u ∈ sphere (0 : ℂ) 1, f u = γ₂ t := fun t => by
    have hm : (γ₂ t : S) ∈ f '' sphere 0 1 :=
      hD.image_sphere ▸ mem_image_of_mem _ (hrange ▸ mem_range_self t)
    exact hm
  have h1D : ∀ t, e (ρ t • unitCircle t) ∈ f '' closedBall 0 1 := fun t => hle _ (hre1 t)
  have hfW₀ : ∀ t, f (W₀ t) = γ₂ t ∧ ‖W₀ t‖ = 1 := fun t => by
    obtain ⟨u, hu, hfu⟩ := h0D t
    simp only [hW₀, ← hfu, hD.left_inv u (sphere_subset_closedBall hu),
      mem_sphere_zero_iff_norm.1 hu, and_self]
  have hfW₁ : ∀ t, f (W₁ t) = δ t ∧ ‖W₁ t‖ ≤ 1 := fun t => by
    obtain ⟨u, hu, hfu⟩ := h1D t
    simp only [hW₁, hδ, ← hfu, hD.left_inv u hu, true_and]
    exact mem_closedBall_zero_iff.1 hu
  have hW₁0 : ∀ t, W₁ t ≠ 0 := fun t h0 => hD.notMem (by
    rw [← hD.apply_zero, ← h0, (hfW₁ t).1]; exact (δ t).2)
  have hW₀0 : ∀ t, W₀ t ≠ 0 := fun t h0 => by simpa [h0] using (hfW₀ t).2
  have hW₀c : Continuous W₀ := hD.continuousOn_inv.comp_continuous
    (continuous_subtype_val.comp γ₂.contMDiff_toFun.continuous)
    fun t => image_mono sphere_subset_closedBall (h0D t)
  have hW₁c : Continuous W₁ := hD.continuousOn_inv.comp_continuous
    (continuous_subtype_val.comp δ.contMDiff_toFun.continuous)
    fun t => by simpa [hδ] using h1D t
  obtain ⟨L₀, hL₀, he₀⟩ := exists_continuous_log hW₀c hW₀0
  obtain ⟨d, hd, hL₀1, hmid⟩ := exists_sign_of_log_circle
    (fun t => show g _ = g _ by rw [γ₂.periodic t]) (fun t => (hfW₀ t).2)
    (fun s t h => γ₂.injective_mod s t (Subtype.ext (by rw [← (hfW₀ s).1, h, (hfW₀ t).1]))) hL₀ he₀
  set b := 1 - a with hb
  have hab : a ≤ b := by linarith
  have hWa : W₁ a = W₀ a := by simp only [hW₀, hW₁, hsame a ⟨by linarith, le_rfl⟩]
  have hWb : W₁ b = W₀ b := by
    have h := hsame (-a) ⟨le_rfl, by linarith⟩
    simp only [hW₀, hW₁, hb, sub_eq_add_neg, add_comm (1 : ℝ) (-a), δ.periodic _, γ₂.periodic _, h]
  obtain ⟨L₁, hL₁, he₁, hL₁a⟩ := (hasLogOn_of_convex (convex_Icc a b) hW₁c.continuousOn
    fun t _ => hW₁0 t).exists_apply_eq (left_mem_Icc.2 hab) (c := L₀ a) ((he₀ a).trans hWa.symm)
  have hre₀ : ∀ t, (L₀ t).re = 0 := fun t => by
    have h1 := (hfW₀ t).2
    rwa [← he₀, Complex.norm_exp, Real.exp_eq_one_iff] at h1
  have hre₁ : ∀ t ∈ Icc a b, (L₁ t).re ≤ 0 := fun t ht => by
    have h1 := (hfW₁ t).2
    rwa [← he₁ t ht, Complex.norm_exp, Real.exp_le_one_iff] at h1
  -- the logarithms agree at the other end
  have hend : L₁ b = L₀ b := by
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
      ((he₁ b (right_mem_Icc.2 hab)).trans (hWb.trans (he₀ b).symm))
    have hne : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, L₁ s - L₁ t ≠ 2 * Real.pi * Complex.I := by
      intro s hs t ht h
      have hexp : W₁ s = W₁ t := by
        rw [← he₁ s hs, ← he₁ t ht, show L₁ s = L₁ t + 2 * Real.pi * Complex.I by
          linear_combination h, exp_add, exp_two_pi_mul_I, mul_one]
      obtain ⟨m, hm⟩ := δ.injective_mod s t (Subtype.ext (by
        rw [← (hfW₁ s).1, hexp, (hfW₁ t).1]))
      have h1 : (-1 : ℝ) < m := by linarith [hs.2, ht.1]
      have h2 : (m : ℝ) < 1 := by linarith [hs.1, ht.2]
      norm_cast at h1 h2
      obtain rfl : m = 0 := by omega
      simp at hm
      simp [hm, Real.pi_ne_zero] at h
    have hRb : (L₁ b).re = 0 := by simp [hn, hre₀]
    have hlt2 := abs_im_sub_lt_two_pi hab hL₁ hre₁ (by rw [hL₁a, hre₀]) hRb hne
    rw [hL₁a, hn] at hlt2
    obtain ⟨h0, h1⟩ := hmid a b (by linarith) (by linarith)
    have hlt3 : |(L₀ b).im - (L₀ a).im + n * (2 * Real.pi)| < 2 * Real.pi := by
      refine lt_of_eq_of_lt (congrArg abs ?_) hlt2
      simp
      ring
    rw [abs_lt] at hlt3
    have hn' : n = 0 ∨ n = -d := by
      have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
      rcases hd with rfl | rfl <;> push_cast at h0 h1
      · have h2 : (-2 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith) hπ.le
        have h3 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (by linarith) hπ.le
        norm_cast at h2 h3
        omega
      · have h2 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (by linarith) hπ.le
        have h3 : (n : ℝ) < 2 := lt_of_mul_lt_mul_right (by linarith) hπ.le
        norm_cast at h2 h3
        omega
    rcases hn' with rfl | rfl
    · simpa using hn
    -- otherwise the radial graph would have a periodic logarithm
    exfalso
    set L : ℝ → ℂ := fun t => if t ≤ a then L₀ t else L₁ t with hL
    have hLc : ContinuousOn L (Icc (-a) b) := by
      rw [← Icc_union_Icc_eq_Icc (by linarith : -a ≤ a) hab]
      refine (hL₀.continuousOn.congr fun t ht => by simp [hL, ht.2]).union_of_isClosed
        (hL₁.congr fun t ht => ?_) isClosed_Icc isClosed_Icc
      rcases ht.1.eq_or_lt with rfl | h
      · simp [hL, hL₁a]
      · simp [hL, not_le.2 h]
    have hbb : -a + 1 = b := by rw [hb]; ring
    refine hD.log_apply_add_one_ne he hle hρ.continuous hρper hρlow hre1 (s := -a) (L := L)
      (hbb ▸ hLc) (fun t ht => ?_) ?_
    · rw [hbb] at ht
      rw [← hδ]
      show exp (L t) = W₁ t
      by_cases h : t ≤ a
      · simp only [hL, if_pos h, he₀, hW₀, hW₁, hsame t ⟨ht.1, h⟩]
      · simp only [hL, if_neg h]
        exact he₁ t ⟨(not_le.1 h).le, ht.2⟩
    · rw [hbb]
      have h3 := hL₀1 (-a)
      rw [hbb] at h3
      simp only [hL, if_pos (show -a ≤ a by linarith), if_neg (show ¬b ≤ a by linarith), hn, h3]
      push_cast
      ring
  -- the straight homotopy of the logarithms
  set F : ℂ → U := fun z =>
    if h : z ∈ closedBall (0 : ℂ) 1 ∧ z ≠ 0 then ⟨f z, hD.mem z h.1 h.2⟩ else γ₂ 0 with hF
  have hFv : ∀ z, z ∈ closedBall (0 : ℂ) 1 → z ≠ 0 → (F z : S) = f z := fun z h h' => by
    simp only [hF, dif_pos (And.intro h h')]
  set Λ : ℝ × ℝ → ℂ := fun p => exp ((1 - p.1) * L₀ p.2 + p.1 * L₁ p.2) with hΛ
  have hΛn : ∀ p : ℝ × ℝ, ‖Λ p‖ = Real.exp (p.1 * (L₁ p.2).re) := fun p => by
    simp [hΛ, Complex.norm_exp, hre₀]
  have hΛmem : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, Λ p ∈ closedBall (0 : ℂ) 1 ∧ Λ p ≠ 0 :=
    fun p hp => ⟨by
      rw [mem_closedBall_zero_iff, hΛn, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hp.1.1 (hre₁ _ hp.2), exp_ne_zero _⟩
  have hG₀ : ∀ t, F (W₀ t) = γ₂ t := fun t => Subtype.ext
    ((hFv _ (mem_closedBall_zero_iff.2 (hfW₀ t).2.le) (hW₀0 t)).trans (hfW₀ t).1)
  have hG₁ : ∀ t, F (W₁ t) = δ t := fun t => Subtype.ext
    ((hFv _ (mem_closedBall_zero_iff.2 (hfW₁ t).2) (hW₁0 t)).trans (hfW₁ t).1)
  have hfix : ∀ t ∈ Icc a b, L₁ t = L₀ t → ∀ s : ℝ, F (Λ (s, t)) = γ₂ t := fun t _ h s => by
    rw [← hG₀ t, ← he₀ t]
    simp only [hΛ, h]
    congr 2
    ring
  refine isFramingMultiple_mk_flatLift_of_sharedArc hE o R A γ₂ δ (α := a / 2) (a := a)
    (half_pos ha) (by linarith) (by linarith) hsame (fun p => F (Λ p)) ?_ (fun p hp => ?_)
    (fun t ht => ?_) (fun t ht => ?_)
    (fun s _ => hfix a (left_mem_Icc.2 hab) hL₁a s) (fun s _ => hfix b (right_mem_Icc.2 hab) hend s)
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (hD.continuousOn.comp ?_ fun p hp => (hΛmem p hp).1)
      fun p hp => hFv _ (hΛmem p hp).1 (hΛmem p hp).2
    refine Complex.continuous_exp.comp_continuousOn (((continuousOn_const.sub
      (continuous_ofReal.comp continuous_fst).continuousOn).mul
      (hL₀.comp continuous_snd).continuousOn).add
      ((continuous_ofReal.comp continuous_fst).continuousOn.mul
        (hL₁.comp continuousOn_snd fun p hp => hp.2)))
  · rintro ⟨u, hu, hFu⟩
    obtain ⟨s, t⟩ := p
    rcases eq_or_ne (L₁ t) (L₀ t) with heq | hneq
    · rw [hfix t hp.2 heq s] at hFu
      obtain ⟨n, hn⟩ := γ₂.injective_mod u t hFu
      have h1 : (0 : ℝ) < n := by linarith [hu.2, hp.2.1]
      have h2 : (n : ℝ) < 1 := by linarith [hu.1, hp.2.2]
      norm_cast at h1 h2
      omega
    rcases hp.1.1.eq_or_lt with hs | hs
    · subst hs
      have h0 : Λ (0, t) = W₀ t := by simp [hΛ, he₀]
      simp only [h0, hG₀] at hFu
      obtain ⟨n, hn⟩ := γ₂.injective_mod u t hFu
      have h1 : (0 : ℝ) < n := by linarith [hu.2, hp.2.1]
      have h2 : (n : ℝ) < 1 := by linarith [hu.1, hp.2.2]
      norm_cast at h1 h2
      omega
    -- inside the disc
    have hta : a < t := hp.2.1.lt_of_ne fun h => hneq (by simp only [show t = a from h.symm, hL₁a])
    have htb : t < b := hp.2.2.lt_of_ne fun h => hneq (by simp only [show t = b from h, hend])
    have hneg : (L₁ t).re < 0 := by
      refine (hre₁ t hp.2).lt_of_ne fun h0 => ?_
      obtain ⟨u', hu', hfu'⟩ := hlt _ (lt_of_eq_of_lt (hre t) (hρoff t ⟨hta, htb⟩))
      have h1 : ‖W₁ t‖ = 1 := by rw [← he₁ t hp.2, Complex.norm_exp, h0, Real.exp_zero]
      rw [hW₁] at h1
      simp only [hδ, ← hfu', hD.left_inv u' (ball_subset_closedBall hu')] at h1
      exact (mem_ball_zero_iff.1 hu').ne h1
    have hball : Λ (s, t) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hΛn, Real.exp_lt_one_iff]
      exact mul_neg_of_pos_of_neg hs hneg
    refine hD.notMem_image_range hball ?_
    rw [← hFv _ (ball_subset_closedBall hball) (exp_ne_zero _), ← hFu]
    exact mem_image_of_mem _ (hrange ▸ mem_range_self u)
  · show F (Λ (0, t)) = γ₂ t
    rw [← hG₀ t, ← he₀ t]
    simp [hΛ]
  · show F (Λ (1, t)) = δ t
    rw [← hG₁ t, ← he₁ t ht]
    simp [hΛ]

/-- The flat lifts of all loops around one puncture differ by framing multiples. -/
theorem isFramingMultiple_mk_flatLift_of_isPeripheralAt (hE : Module.finrank ℝ E = 2)
    (o : ManifoldOrientation I U) (R : Type*) [CommRing R] (A : Rˣ) {δ : SimpleClosedCurve I U}
    (hγ : γ.IsPeripheralAt v) (hδ : δ.IsPeripheralAt v) :
    IsFramingMultiple (thickeningOrientation o) R A (SkeinModule.mk _ _ _ γ.flatLift)
      (SkeinModule.mk _ _ _ δ.flatLift) := by
  obtain ⟨e, he, h⟩ := exists_loop_isFramingMultiple hE o R A hγ
  obtain ⟨e', he', h'⟩ := exists_loop_isFramingMultiple hE o R A hδ
  obtain ⟨r, hr, η, h1, h2⟩ := he.exists_loop_isIsotopic_loop hE he'
  refine (h.trans (.of_eq ?_)).trans h'.symm
  rw [SkeinModule.mk_eq_mk_of_isIsotopic (he.loop_isIsotopic one_pos hr).flatLift,
    SkeinModule.mk_eq_mk_of_isIsotopic h1.flatLift, SkeinModule.mk_eq_mk_of_isIsotopic h2.flatLift]

/-- At a parameter with `(-A) ^ N = 1`, `N` odd, all loops around a puncture have the same class. -/
theorem mk_flatLift_eq_of_isPeripheralAt (hE : Module.finrank ℝ E = 2)
    (o : ManifoldOrientation I U) {R : Type*} [CommRing R] {A : Rˣ} {N : ℕ} (hN : Odd N)
    (hA : (-A) ^ N = 1) {δ : SimpleClosedCurve I U} (hγ : γ.IsPeripheralAt v)
    (hδ : δ.IsPeripheralAt v) :
    SkeinAlgebra.mk o R A γ.flatLift = SkeinAlgebra.mk o R A δ.flatLift :=
  mk_flatLift_eq_of_isFramingMultiple hE o hN hA γ δ
    (isFramingMultiple_mk_flatLift_of_isPeripheralAt hE o _ _ hγ hδ)

end Canon.Skein

end
