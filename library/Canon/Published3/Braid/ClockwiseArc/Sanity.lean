import Canon.Published3.Braid.ClockwiseArc
import Canon.Knot.Transverse.BraidAxis
import Canon.Lemmas.Knot.WindingLoop
import Canon.Knot.Standard

/-!
# Tests for the clockwise arcs of a link

* In cylindrical coordinates the angle decreases along a clockwise arc, and its derivative has
  simple zeros at the two ends.
* Just before and just after a clockwise arc the component turns counterclockwise, and two
  clockwise arcs of a component do not overlap.
* Every time at which a component in general position turns clockwise lies in a clockwise arc,
  unless the component never turns counterclockwise.  So a link in general position is a closed
  braid when no clockwise arcs are left.
* The clockwise arcs of a knot that winds once around the axis and runs backwards for a while.
-/

noncomputable section

namespace Published3.ClockwiseArcTest

open Real Set Filter Topology
open scoped Manifold ContDiff

variable {m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {i : Fin m} {a b : ℝ}

theorem contDiff_angularMomentum (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (i : Fin m) :
    ContDiff ℝ ∞ (angularMomentum L i) := by
  have hc (j : Fin 3) : ContDiff ℝ ∞ fun t => L i t j :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (L.contDiff i)
  have hd (j : Fin 3) : ContDiff ℝ ∞ fun t => deriv (L i) t j :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (contDiff_infty_iff_deriv.1 (L.contDiff i)).2
  exact ((hc 0).mul (hd 1)).sub ((hc 1).mul (hd 0))

theorem periodic_angularMomentum (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (i : Fin m) :
    Function.Periodic (angularMomentum L i) (2 * π) := fun t => by
  have h := deriv_comp_add_const (f := L i) (a := 2 * π) (x := t)
  rw [funext (L.periodic i)] at h
  rw [angularMomentum, angularMomentum, L.periodic i t, ← h]

/-- Near a simple zero a function takes negative values on one side and positive ones on the
other. -/
theorem exists_sign_change {f : ℝ → ℝ} {c f' : ℝ} (hf : HasDerivAt f f' c) (h0 : f c = 0)
    (h : f' ≠ 0) : ∃ δ > 0, ∀ s, 0 < |s - c| → |s - c| < δ → 0 < f s * (f' * (s - c)) := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 hf
  have h2 : ∀ᶠ s in 𝓝[≠] c, 0 < f' * slope f c s := by
    have := (h1.const_mul f').eventually_const_lt (u := 0) (mul_self_pos.2 h)
    exact this
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h2
  obtain ⟨δ, hδ, hs⟩ := h2
  refine ⟨δ, hδ, fun s hs0 hsδ => ?_⟩
  have hne : s - c ≠ 0 := abs_pos.1 hs0
  have h3 := hs (by rwa [Real.dist_eq]) (sub_ne_zero.1 hne)
  rw [slope_def_field, h0, sub_zero] at h3
  have h4 : f' * (f s / (s - c)) * (s - c) ^ 2 = f s * (f' * (s - c)) := by
    field_simp
  exact h4 ▸ mul_pos h3 (by positivity)

/-- In cylindrical coordinates: the angle decreases along the arc, and its derivative has simple
zeros at the ends. -/
theorem isClockwiseArc_iff_angle {r θ : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hθ : ContDiff ℝ ∞ θ)
    (h : ∀ t, 0 < r t ∧ L i t 0 = r t * cos (θ t) ∧ L i t 1 = r t * sin (θ t)) :
    IsClockwiseArc L i a b ↔ a < b ∧ (∀ t ∈ Ioo a b, deriv θ t < 0) ∧
      (deriv θ a = 0 ∧ deriv (deriv θ) a ≠ 0) ∧ deriv θ b = 0 ∧ deriv (deriv θ) b ≠ 0 := by
  have hθ1 : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
  have key : angularMomentum L i = fun t => r t ^ 2 * deriv θ t := by
    funext t
    have hd (j : Fin 3) : deriv (L i) t j = deriv (fun t => L i t j) t :=
      deriv_euclidean_apply ((L.contDiff i).differentiable (by simp) t) j
    have hr' := (hr.differentiable (by simp) t).hasDerivAt
    have hθ' := (hθ.differentiable (by simp) t).hasDerivAt
    rw [angularMomentum, hd, hd, funext fun t => (h t).2.1, funext fun t => (h t).2.2,
      (hr'.fun_mul hθ'.cos).deriv, (hr'.fun_mul hθ'.sin).deriv, (h t).2.1, (h t).2.2]
    linear_combination r t ^ 2 * deriv θ t * sin_sq_add_cos_sq (θ t)
  have hsq (t : ℝ) : 0 < r t ^ 2 := pow_pos (h t).1 2
  have hz (t : ℝ) : (angularMomentum L i t = 0 ∧ deriv (angularMomentum L i) t ≠ 0) ↔
      deriv θ t = 0 ∧ deriv (deriv θ) t ≠ 0 := by
    rw [key]
    have h1 : r t ^ 2 * deriv θ t = 0 ↔ deriv θ t = 0 := by simp [(h t).1.ne']
    refine (and_congr_left' h1).trans (and_congr_right fun h0 => not_congr ?_)
    rw [(((hr.pow 2).differentiable (by simp) t).hasDerivAt.fun_mul
      (hθ1.differentiable (by simp) t).hasDerivAt).deriv, h0]
    simp [(h t).1.ne']
  rw [IsClockwiseArc]
  refine and_congr_right fun _ => and_congr (forall₂_congr fun t _ => ?_) ?_
  · rw [key]
    exact ⟨fun h1 => by_contra fun h2 => absurd (mul_nonneg (hsq t).le (not_lt.1 h2)) h1.not_ge,
      fun h1 => mul_neg_of_pos_of_neg (hsq t) h1⟩
  · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, hz]

/-- Before and after a clockwise arc the component turns counterclockwise for a while. -/
theorem exists_counterclockwise (h : IsClockwiseArc L i a b) :
    ∃ δ > 0, (∀ t ∈ Ioo (a - δ) a, 0 < angularMomentum L i t) ∧
      ∀ t ∈ Ioo b (b + δ), 0 < angularMomentum L i t := by
  obtain ⟨hab, hneg, hz⟩ := h
  have hd (t : ℝ) := ((contDiff_angularMomentum L i).differentiable (by simp) t).hasDerivAt
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_sign_change (hd a) (hz a (by simp)).1 (hz a (by simp)).2
  obtain ⟨δ₂, hδ₂, h2⟩ := exists_sign_change (hd b) (hz b (by simp)).1 (hz b (by simp)).2
  -- the derivative is negative at `a` and positive at `b`
  have ha : deriv (angularMomentum L i) a < 0 := by
    set s := a + min (δ₁ / 2) ((b - a) / 2) with hs
    have hm : 0 < min (δ₁ / 2) ((b - a) / 2) := lt_min (by linarith) (by linarith)
    have hm1 := min_le_left (δ₁ / 2) ((b - a) / 2)
    have hm2 := min_le_right (δ₁ / 2) ((b - a) / 2)
    have e : |s - a| = s - a := abs_of_pos (by linarith)
    have h3 := h1 s (by rw [e]; linarith) (by rw [e]; linarith)
    have h4 := hneg s ⟨by linarith, by linarith⟩
    by_contra h5
    exact absurd h3 (mul_nonpos_of_nonpos_of_nonneg h4.le
      (mul_nonneg (not_lt.1 h5) (by linarith))).not_gt
  have hb : 0 < deriv (angularMomentum L i) b := by
    set s := b - min (δ₂ / 2) ((b - a) / 2) with hs
    have hm : 0 < min (δ₂ / 2) ((b - a) / 2) := lt_min (by linarith) (by linarith)
    have hm1 := min_le_left (δ₂ / 2) ((b - a) / 2)
    have hm2 := min_le_right (δ₂ / 2) ((b - a) / 2)
    have e : |s - b| = -(s - b) := abs_of_neg (by linarith)
    have h3 := h2 s (by rw [e]; linarith) (by rw [e]; linarith)
    have h4 := hneg s ⟨by linarith, by linarith⟩
    by_contra h5
    exact absurd h3 (mul_nonpos_of_nonpos_of_nonneg h4.le
      (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h5) (by linarith))).not_gt
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_, fun t ht => ?_⟩
  · have e : |t - a| = -(t - a) := abs_of_neg (by linarith [ht.2])
    have h3 := h1 t (by rw [e]; linarith [ht.2]) (by
      rw [e]
      linarith [ht.1, min_le_left δ₁ δ₂])
    exact pos_of_mul_pos_left h3 (mul_nonneg_of_nonpos_of_nonpos ha.le (by linarith [ht.2]))
  · have e : |t - b| = t - b := abs_of_pos (by linarith [ht.1])
    have h3 := h2 t (by rw [e]; linarith [ht.1]) (by
      rw [e]
      linarith [ht.2, min_le_right δ₁ δ₂])
    exact pos_of_mul_pos_left h3 (mul_nonneg hb.le (by linarith [ht.1]))

/-- Two clockwise arcs of one component are equal or have no inner time in common. -/
theorem eq_or_disjoint {c d : ℝ} (h : IsClockwiseArc L i a b) (h' : IsClockwiseArc L i c d) :
    (a = c ∧ b = d) ∨ Disjoint (Ioo a b) (Ioo c d) := by
  refine or_iff_not_imp_right.2 fun hd => ?_
  obtain ⟨t, ht, ht'⟩ := not_disjoint_iff.1 hd
  -- an end of one arc is no inner time of the other
  have key {a b c d : ℝ} (h : IsClockwiseArc L i a b) (h' : IsClockwiseArc L i c d) {s : ℝ}
      (hs : s = a ∨ s = b) : s ∉ Ioo c d := fun hs' =>
    (h'.2.1 s hs').ne (h.2.2 s hs).1
  have h1 := key h h' (Or.inl rfl)
  have h2 := key h h' (Or.inr rfl)
  have h3 := key h' h (Or.inl rfl)
  have h4 := key h' h (Or.inr rfl)
  simp only [mem_Ioo, not_and, not_lt] at h1 h2 h3 h4 ht ht'
  constructor
  · rcases lt_trichotomy a c with hac | hac | hac
    · linarith [h3 hac]
    · exact hac
    · linarith [h1 hac]
  · rcases lt_trichotomy b d with hbd | hbd | hbd
    · exact absurd (h2 (by linarith)) (by linarith)
    · exact hbd
    · exact absurd (h4 (by linarith)) (by linarith)

/-- **Every clockwise time lies in a clockwise arc.**  Let the angular momentum of a component have
only simple zeros, and let the component not turn clockwise all the time.  Then every time at which
it turns clockwise is inside one of its clockwise arcs. -/
theorem exists_isClockwiseArc
    (hz : ∀ t, angularMomentum L i t = 0 → deriv (angularMomentum L i) t ≠ 0) {s t : ℝ}
    (hs : 0 ≤ angularMomentum L i s) (ht : angularMomentum L i t < 0) :
    ∃ a b, t ∈ Ioo a b ∧ IsClockwiseArc L i a b := by
  have hcont : Continuous (angularMomentum L i) := (contDiff_angularMomentum L i).continuous
  have hper := periodic_angularMomentum L i
  obtain ⟨s₁, hs₁, hs₁'⟩ : ∃ s₁ < t, 0 ≤ angularMomentum L i s₁ := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((s - t) / (2 * π))
    refine ⟨s - k * (2 * π), ?_, by rwa [hper.sub_nat_mul_eq]⟩
    have := (div_lt_iff₀ two_pi_pos).1 hk
    linarith
  obtain ⟨s₂, hs₂, hs₂'⟩ : ∃ s₂ > t, 0 ≤ angularMomentum L i s₂ := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((t - s) / (2 * π))
    refine ⟨s + k * (2 * π), ?_, by rwa [hper.nat_mul k s]⟩
    have := (div_lt_iff₀ two_pi_pos).1 hk
    linarith
  have hclosed : IsClosed {x | 0 ≤ angularMomentum L i x} := isClosed_le continuous_const hcont
  obtain ⟨a, ⟨ha1, ha2⟩, ha3⟩ := ((isCompact_Icc (a := s₁) (b := t)).inter_right
    hclosed).exists_isGreatest ⟨s₁, ⟨le_rfl, hs₁.le⟩, hs₁'⟩
  obtain ⟨b, ⟨hb1, hb2⟩, hb3⟩ := ((isCompact_Icc (a := t) (b := s₂)).inter_right
    hclosed).exists_isLeast ⟨s₂, ⟨hs₂.le, le_rfl⟩, hs₂'⟩
  have hat : a < t := lt_of_le_of_ne ha1.2 fun e => absurd ht (e ▸ ha2 : _ ≤ _).not_gt
  have htb : t < b := lt_of_le_of_ne hb1.1 fun e => absurd ht (e ▸ hb2 : _ ≤ _).not_gt
  have hneg : ∀ x ∈ Ioo a b, angularMomentum L i x < 0 := fun x hx => by
    by_contra h
    rcases le_total x t with hxt | hxt
    · exact absurd (ha3 ⟨⟨ha1.1.trans hx.1.le, hxt⟩, not_lt.1 h⟩) hx.1.not_ge
    · exact absurd (hb3 ⟨⟨hxt, hx.2.le.trans hb1.2⟩, not_lt.1 h⟩) hx.2.not_ge
  have hle : ∀ x ∈ Icc a b, angularMomentum L i x ≤ 0 := by
    rw [← closure_Ioo (hat.trans htb).ne]
    exact closure_minimal (fun x hx => (hneg x hx).le) (isClosed_le hcont continuous_const)
  have ha0 := le_antisymm (hle a ⟨le_rfl, (hat.trans htb).le⟩) ha2
  have hb0 := le_antisymm (hle b ⟨(hat.trans htb).le, le_rfl⟩) hb2
  refine ⟨a, b, ⟨hat, htb⟩, hat.trans htb, hneg, ?_⟩
  rintro x (rfl | rfl)
  exacts [⟨ha0, hz _ ha0⟩, ⟨hb0, hz _ hb0⟩]

/-- **A link in general position is a closed braid when no clockwise arcs are left.**  Let the
angular momentum of every component have only simple zeros and be positive somewhere. -/
theorem isClosedBraidAboutAxis_iff
    (hz : ∀ i t, angularMomentum L i t = 0 → deriv (angularMomentum L i) t ≠ 0)
    (hp : ∀ i, ∃ t, 0 < angularMomentum L i t) :
    L.IsClosedBraidAboutAxis ↔ ∀ i a b, ¬ IsClockwiseArc L i a b := by
  constructor
  · intro h i a b hab
    obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab.1
    exact absurd (hab.2.1 t ht) (h i t).not_gt
  · intro h i t
    obtain ⟨s, hs⟩ := hp i
    have hnn (x : ℝ) : 0 ≤ angularMomentum L i x := by
      by_contra hx
      obtain ⟨a, b, -, hab⟩ := exists_isClockwiseArc (hz i) hs.le (not_le.1 hx)
      exact h i a b hab
    refine lt_of_le_of_ne (hnn t) fun h0 => ?_
    have hmin : IsLocalMin (angularMomentum L i) t :=
      Eventually.of_forall fun x => (h0.symm.trans_le (hnn x) : _ ≤ _)
    exact hz i t h0.symm hmin.deriv_eq_zero

/-- Example. The knot that winds once around the axis with the angular velocity `1 + 2 cos t` turns
clockwise from `2π/3` to `4π/3`. -/
theorem isClockwiseArc_windingLoop :
    IsClockwiseArc (Knot.windingLoop 2) 0 (2 * π / 3) (4 * π / 3) := by
  have hm : angularMomentum (Knot.windingLoop 2) 0 =
      fun t => (2 + cos t) ^ 2 * (1 + 2 * cos t) := funext (Knot.windingLoop_angular 2 0)
  have hc1 : cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have hc2 : cos (4 * π / 3) = -(1 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]
  have hs1 : sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have hs2 : sin (4 * π / 3) = -(√3 / 2) := by
    rw [show 4 * π / 3 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]
  have hd (t : ℝ) (h : cos t = -(1 / 2)) :
      deriv (angularMomentum (Knot.windingLoop 2) 0) t = -(9 / 2) * sin t := by
    have h1 : HasDerivAt (fun t => (2 + cos t) ^ 2) (2 * (2 + cos t) * -sin t) t := by
      simpa using ((hasDerivAt_cos t).const_add 2).fun_pow 2
    have h2 : HasDerivAt (fun t => 1 + 2 * cos t) (2 * -sin t) t :=
      ((hasDerivAt_cos t).const_mul 2).const_add 1
    rw [hm, (h1.fun_mul h2).deriv, h]
    ring
  refine ⟨by linarith [pi_pos], fun t ht => ?_, ?_⟩
  · rw [hm]
    refine mul_neg_of_pos_of_neg (pow_pos (by linarith [neg_one_le_cos t]) 2) ?_
    have h1 : cos (t - π) > 1 / 2 := by
      rw [← cos_abs, ← cos_pi_div_three]
      exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
        (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [cos_sub_pi] at h1
    linarith
  · rintro t (rfl | rfl)
    · refine ⟨by rw [hm]; norm_num [hc1], ?_⟩
      rw [hd _ hc1, hs1]
      norm_num
    · refine ⟨by rw [hm]; norm_num [hc2], ?_⟩
      rw [hd _ hc2, hs2]
      norm_num

/-- Non-example. The unit circle run clockwise turns clockwise all the time: no time begins or ends
a clockwise arc. -/
theorem not_isClockwiseArc_reverse_unknot (a b : ℝ) :
    ¬ IsClockwiseArc Knot.unknot.reverse 0 a b := by
  intro h
  have h0 := (h.2.2 a (by simp)).1
  have hfun : (Knot.unknot.reverse 0 : ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun t => Knot.unknotCurve (-t) := rfl
  rw [angularMomentum, hfun, deriv_comp_neg, (Knot.hasDerivAt_unknotCurve _).deriv] at h0
  simp [Knot.unknotCurve] at h0
  nlinarith [sin_sq_add_cos_sq a]

end Published3.ClockwiseArcTest

end
