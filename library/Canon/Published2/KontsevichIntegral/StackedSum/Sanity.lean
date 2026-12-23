import Canon.Published2.KontsevichIntegral.StackedSum
import Canon.Lemmas.Kontsevich.Sum.Final
import Canon.Lemmas.Links2.WaveKnot

/-!
# Tests for knots stacked one above the other

* For Morse knots the Kontsevich integral of the sum is the product of those of the summands, and
  two critical points are lost.
* Every connected sum of two knots can be drawn in this way, up to isotopy.
* Example: a circle with waves above and below a plane is the sum of a circle with waves below it
  and a circle with waves above it.
* The plane meets the sum: points of the sum are above it, and points are below it. The hump is not
  the sum of two humps.
-/

namespace Published2.KontsevichIntegral.StackedSumSanity

open Set
open Kontsevich (Knot3 integral numCritical hump)
open Published2.Links.WaveKnot

variable {K₁ K₂ K : Knot3} {h : ℝ}

/-- If two functions agree inside an interval, their values and slopes agree at its ends. -/
private theorem eqOn_of_eqOn_Ioo {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (hab : a < b) (e : EqOn f g (Ioo a b)) : EqOn f g (Icc a b) := by
  rw [← closure_Ioo hab.ne]
  exact e.closure hf hg

/-- The position in which the proof of the product formula puts the three knots. -/
private theorem exists_isStacked (H : IsStackedSum h K₁ K₂ K) :
    ∃ a b c d : ℝ, Kontsevich.Invariance.IsStacked K₁ K₂ K a b c d h := by
  obtain ⟨a, b, hab, hba, hu, hl, hup, hlow, ⟨c, ⟨hc, hc0⟩, hcu⟩, ⟨d, ⟨hd, hd0⟩, hdu⟩⟩ := H
  have hC (J : Knot3) : Continuous (J.height 0) := (J.contDiff_height 0).continuous
  have hD (J : Knot3) : Continuous (deriv (J.height 0)) :=
    (J.contDiff_height 0).continuous_deriv (by simp)
  have hP (J : Knot3) : J.height 0 (a + 2 * Real.pi) = J.height 0 a := by
    simp only [Knot.Link.height, J.periodic 0 a]
  have ge {J : Knot3} (e : ∀ t ∈ Ioo a b, h < J.height 0 t) : ∀ t ∈ Icc a b, h ≤ J.height 0 t := by
    intro t ht
    rw [← closure_Ioo hab.ne] at ht
    exact closure_minimal (fun x hx => (e x hx).le) (isClosed_le continuous_const (hC J)) ht
  have le {J : Knot3} (e : ∀ t ∈ Ioo b (a + 2 * Real.pi), J.height 0 t < h) :
      ∀ t ∈ Icc b (a + 2 * Real.pi), J.height 0 t ≤ h := by
    intro t ht
    rw [← closure_Ioo hba.ne] at ht
    exact closure_minimal (fun x hx => (e x hx).le) (isClosed_le (hC J) continuous_const) ht
  have g1 := ge fun t ht => (hup t ht).1
  have g2 := ge fun t ht => (hup t ht).2
  have l1 := le fun t ht => (hlow t ht).1
  have l2 := le fun t ht => (hlow t ht).2
  have ends {J : Knot3} (g : ∀ t ∈ Icc a b, h ≤ J.height 0 t)
      (l : ∀ t ∈ Icc b (a + 2 * Real.pi), J.height 0 t ≤ h) :
      J.height 0 a = J.height 0 b ∧ J.height 0 b = J.height 0 (a + 2 * Real.pi) := by
    have e1 := g a (left_mem_Icc.2 hab.le)
    have e2 := g b (right_mem_Icc.2 hab.le)
    have e3 := l b (left_mem_Icc.2 hba.le)
    have e4 := l _ (right_mem_Icc.2 hba.le)
    rw [hP J] at e4 ⊢
    constructor <;> linarith
  obtain ⟨c', hc', hc'0⟩ := exists_deriv_eq_zero hab (hC K₁).continuousOn (ends g1 l1).1
  obtain ⟨d', hd', hd'0⟩ := exists_deriv_eq_zero hba (hC K₂).continuousOn (ends g2 l2).2
  have ec := hcu c' ⟨Ioo_subset_Icc_self hc', hc'0⟩
  have ed := hdu d' ⟨Ioo_subset_Icc_self hd', hd'0⟩
  have du (J J' : Knot3) {x y : ℝ} (hxy : x < y) (e : ∀ t ∈ Icc x y, J 0 t = J' 0 t) :
      EqOn (deriv (J.height 0)) (deriv (J'.height 0)) (Icc x y) := by
    refine eqOn_of_eqOn_Ioo (hD J) (hD J') hxy fun t ht => Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [Knot.Link.height, e s (Ioo_subset_Icc_self hs)]
  exact ⟨a, b, c, d,
    { lt := hab
      lt_period := hba
      eq_upper := hu
      eq_lower := hl
      deriv_upper := du K K₂ hab hu
      deriv_lower := du K K₁ hba hl
      upper_gt := fun t ht => (hup t ht).2
      upper_ge := g2
      upper_le := l2
      lower_lt := fun t ht => (hlow t ht).1
      lower_le := l1
      lower_ge := g1
      cup_mem := ed ▸ hd'
      cup_deriv := hd0
      cup_crit := fun t ht e => hdu t ⟨ht, e⟩
      cap_mem := ec ▸ hc'
      cap_deriv := hc0
      cap_crit := fun t ht e => hcu t ⟨ht, e⟩ }⟩

/-- **The Kontsevich integral is multiplicative**: for Morse knots the integral of the sum is the
product of those of the summands. -/
theorem integral_eq_mul (H : IsStackedSum h K₁ K₂ K) (h₁ : K₁.IsMorse) (h₂ : K₂.IsMorse)
    (hK : K.IsMorse) : integral K = integral K₂ * integral K₁ := by
  obtain ⟨a, b, c, d, hS⟩ := exists_isStacked H
  obtain ⟨M, U, L, p, q, hM, hU, hL, -, -, -, hMUL⟩ := hS.exists_isSum h₁ h₂ hK
  exact Kontsevich.integral_eq_mul_of_isSum hK h₂ h₁ hM hU hL hMUL

/-- The maximum of the cap and the minimum of the cup are lost in the sum. -/
theorem numCritical_add_two (H : IsStackedSum h K₁ K₂ K) (h₁ : K₁.IsMorse) (h₂ : K₂.IsMorse)
    (hK : K.IsMorse) : numCritical K 0 + 2 = numCritical K₁ 0 + numCritical K₂ 0 := by
  obtain ⟨a, b, c, d, hS⟩ := exists_isStacked H
  obtain ⟨M, U, L, p, q, hM, hU, hL, -, -, -, hMUL⟩ := hS.exists_isSum h₁ h₂ hK
  rw [Kontsevich.numCritical_add_two_of_isSum hM hU hL hMUL, add_comm]

/-- A function that is not below the level `h` between two points of this level, and has just one
critical point there, is above the level. -/
private theorem lt_of_unique_critical {f : ℝ → ℝ} (hf : Continuous f) {a b c t : ℝ} (ha : f a = h)
    (ht : t ∈ Ioo a b) (hle : ∀ s ∈ Icc a b, h ≤ f s)
    (hc : ∀ s ∈ Icc a b, deriv f s = 0 → s = c) : h < f t := by
  refine (hle t (Ioo_subset_Icc_self ht)).lt_of_ne fun e => ?_
  have h1 : deriv f t = 0 := IsLocalMin.deriv_eq_zero <| by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact e ▸ hle s (Ioo_subset_Icc_self hs)
  obtain ⟨s, hs, hs0⟩ := exists_deriv_eq_zero ht.1 hf.continuousOn (ha.trans e)
  exact hs.2.ne ((hc s ⟨hs.1.le, (hs.2.trans ht.2).le⟩ hs0).trans
    (hc t (Ioo_subset_Icc_self ht) h1).symm)

/-- Every connected sum of two knots can be drawn with one summand above the other. -/
theorem exists_isStackedSum {L₁ L₂ L : Knot3} (H : Knot.IsConnectedSum L₁ L₂ L) :
    ∃ K₁ K₂ K : Knot3, K₁.IsotopicB L₁ ∧ K₂.IsotopicB L₂ ∧ K.IsotopicB L ∧
      K₁.IsMorse ∧ K₂.IsMorse ∧ K.IsMorse ∧ IsStackedSum 0 K₁ K₂ K := by
  obtain ⟨K₁, K₂, K, a, b, c, d, i₁, i₂, i, h₁, h₂, hK, S⟩ :=
    Kontsevich.Invariance.exists_isStacked_of_isConnectedSum H
  have hC (J : Knot3) : Continuous (J.height 0) := (J.contDiff_height 0).continuous
  have hP (J : Knot3) : J.height 0 (a + 2 * Real.pi) = J.height 0 a := by
    simp only [Knot.Link.height, J.periodic 0 a]
  have e1 : K₁.height 0 a = 0 :=
    le_antisymm (hP K₁ ▸ S.lower_le _ (right_mem_Icc.2 S.lt_period.le))
      (S.lower_ge a (left_mem_Icc.2 S.lt.le))
  have e2 : K₂.height 0 b = 0 :=
    le_antisymm (S.upper_le b (left_mem_Icc.2 S.lt_period.le)) (S.upper_ge b (right_mem_Icc.2 S.lt.le))
  refine ⟨K₁, K₂, K, i₁, i₂, i, h₁, h₂, hK, a, b, S.lt, S.lt_period, S.eq_upper, S.eq_lower,
    fun t ht => ⟨lt_of_unique_critical (hC K₁) e1 ht S.lower_ge S.cap_crit, S.upper_gt t ht⟩,
    fun t ht => ⟨S.lower_lt t ht, neg_pos.1 ?_⟩,
    ⟨c, ⟨Ioo_subset_Icc_self S.cap_mem, S.cap_deriv⟩, fun t ht => S.cap_crit t ht.1 ht.2⟩,
    ⟨d, ⟨Ioo_subset_Icc_self S.cup_mem, S.cup_deriv⟩, fun t ht => S.cup_crit t ht.1 ht.2⟩⟩
  refine lt_of_unique_critical (f := fun s => -K₂.height 0 s) (c := d) (hC K₂).neg (by simp [e2]) ht
    (fun s hs => neg_nonneg.2 (S.upper_le s hs)) fun s hs hs0 => S.cup_crit s hs ?_
  simpa using hs0

/-- Some points of the sum are above the plane. -/
theorem exists_lt_height (H : IsStackedSum h K₁ K₂ K) : ∃ t, h < K.height 0 t := by
  obtain ⟨a, b, hab, -, hu, -, hup, -⟩ := H
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  refine ⟨(a + b) / 2, ?_⟩
  rw [Knot.Link.height, hu _ (Ioo_subset_Icc_self hm)]
  exact (hup _ hm).2

/-- Some points of the sum are below the plane. -/
theorem exists_height_lt (H : IsStackedSum h K₁ K₂ K) : ∃ t, K.height 0 t < h := by
  obtain ⟨a, b, -, hba, -, hl, -, hlow, -⟩ := H
  have hm : (b + (a + 2 * Real.pi)) / 2 ∈ Ioo b (a + 2 * Real.pi) := ⟨by linarith, by linarith⟩
  refine ⟨(b + (a + 2 * Real.pi)) / 2, ?_⟩
  rw [Knot.Link.height, hl _ (Ioo_subset_Icc_self hm)]
  exact (hlow _ hm).1

/-- The hump, a curve with two maxima, is not the sum of two humps: this has three maxima. -/
theorem not_isStackedSum_hump : ¬ IsStackedSum h hump hump hump := fun H => by
  have e := numCritical_add_two H Kontsevich.Invariance.isMorse_hump
    Kontsevich.Invariance.isMorse_hump Kontsevich.Invariance.isMorse_hump
  rw [Kontsevich.Invariance.numCritical_hump] at e
  omega

/-- **Example.** A circle with waves above and below the plane is the sum of a circle with waves
below it and a circle with waves above it. -/
theorem isStackedSum_wave (c d : NNReal) : IsStackedSum 0 (wave 0 d) (wave c 0) (wave c d) := by
  have hpi := Real.pi_pos
  have up {t : ℝ} (ht : t ∈ Icc 0 Real.pi) : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have low {t : ℝ} (ht : t ∈ Icc Real.pi (0 + 2 * Real.pi)) : Real.sin t ≤ 0 := by
    have := up (t := t - Real.pi) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Real.sin_sub_pi] at this
    linarith
  have low' {t : ℝ} (ht : t ∈ Ioo Real.pi (0 + 2 * Real.pi)) : Real.sin t < 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := t - Real.pi) (by linarith [ht.1]) (by linarith [ht.2])
    rw [Real.sin_sub_pi] at this
    linarith
  have wave_eq {c d c' d' : NNReal} {t : ℝ} (e : waveHeight c d t = waveHeight c' d' t) :
      wave c d 0 t = wave c' d' 0 t :=
    congrArg (fun x => (!₂[Real.cos t, 0, x] : EuclideanSpace ℝ (Fin 3))) e
  refine ⟨0, Real.pi, hpi, by linarith, fun t ht => wave_eq ?_, fun t ht => wave_eq ?_,
    fun t ht => ?_, fun t ht => ⟨waveHeight_neg (low' ht), waveHeight_neg (low' ht)⟩,
    ⟨Real.pi / 2, ⟨⟨by linarith, by linarith⟩, ?_⟩, fun t ht => ?_⟩,
    ⟨Real.pi / 2 + Real.pi, ⟨⟨by linarith, by linarith⟩, ?_⟩, fun t ht => ?_⟩⟩
  · rw [waveHeight_of_nonneg (up ht), waveHeight_of_nonneg (up ht)]
  · rw [waveHeight_of_nonpos (low ht), waveHeight_of_nonpos (low ht)]
  · have := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    exact ⟨waveHeight_pos this, waveHeight_pos this⟩
  · exact (deriv_waveHeight (.inl rfl) (.inr (up ⟨by linarith, by linarith⟩))).trans
      Real.cos_pi_div_two
  · have h1 : Real.cos t = 0 := (deriv_waveHeight (.inl rfl) (.inr (up ht.1))).symm.trans ht.2
    exact Real.injOn_cos ht.1 ⟨by linarith, by linarith⟩ (h1.trans Real.cos_pi_div_two.symm)
  · refine (deriv_waveHeight (.inr (low ⟨by linarith, by linarith⟩)) (.inl rfl)).trans ?_
    rw [Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  · have h1 : Real.cos t = 0 := (deriv_waveHeight (.inr (low ht.1)) (.inl rfl)).symm.trans ht.2
    have h2 : Real.cos (t - Real.pi) = Real.cos (Real.pi / 2) := by
      rw [Real.cos_sub_pi, h1, Real.cos_pi_div_two, neg_zero]
    exact sub_eq_iff_eq_add.1 (Real.injOn_cos ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
      ⟨by linarith, by linarith⟩ h2)

end Published2.KontsevichIntegral.StackedSumSanity
