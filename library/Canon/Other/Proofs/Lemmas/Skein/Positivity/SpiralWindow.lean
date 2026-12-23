import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralResolution

/-!
# The two smoothings of a linear double point

At a linear double point of a symmetric loop one smoothing is the loop reflected there and the
other the two capped halves. The widths of the caps of the halves may be replaced by increasing
ones along a smooth family, without changing the classes.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.SymmetricLoop

open ClassicalSkeinAlgebra Skein.Torus

variable {S : MarkedSurface} {L : SymmetricLoop} {v₀ r a ε : ℝ} {m : ℤ}

lemma IsLinearAt.eventually_eq (h : L.IsLinearAt v₀ r a m) {v : ℝ} (hv : |v - v₀| < r) :
    L.x =ᶠ[𝓝 v] fun u => m + a * (u - v₀) := by
  filter_upwards [(show Continuous fun u : ℝ => |u - v₀| by fun_prop).continuousAt.eventually
    (gt_mem_nhds hv)] with u hu
  exact h.eq u hu

lemma IsLinearAt.x_eq (h : L.IsLinearAt v₀ r a m) : L.x v₀ = m := by
  simpa using h.eq v₀ (by simpa using h.pos)

lemma IsLinearAt.deriv_eq (h : L.IsLinearAt v₀ r a m) {v : ℝ} (hv : |v - v₀| < r) :
    deriv L.x v = a := by
  rw [(h.eventually_eq hv).deriv_eq]
  exact ((((hasDerivAt_id v).sub_const v₀).const_mul a).const_add _).deriv.trans (mul_one a)

lemma IsLinearAt.eventually_symm (h : L.IsLinearAt v₀ r a m) :
    ∀ᶠ s in 𝓝 (0 : ℝ), L.x (v₀ - s) = 2 * m - L.x (v₀ + s) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) h.pos] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [h.eq _ (by simpa [abs_sub_comm] using hs), h.eq _ (by simpa using hs)]
  ring

lemma x_one_add (L : SymmetricLoop) (τ : ℝ) : L.x (1 + τ) = 2 * L.last - L.x (1 - τ) := by
  rw [show 1 + τ = -(1 - τ) + 2 by ring, L.x_add_two, L.x_neg]
  ring

lemma y_one_add (L : SymmetricLoop) (τ : ℝ) : L.y (1 + τ) = L.y (1 - τ) := by
  rw [show 1 + τ = -(1 - τ) + 2 by ring, L.y_periodic, L.y_neg]

/-- The loop reflected at a linear double point, where it turns back by the width of a
smoothing. -/
theorem exists_reflected (hL : L.IsIncreasing) (hlin : L.IsLinearAt v₀ r a m) :
    ∃ T : SymmetricLoop, T.first = L.first ∧ T.last = 2 * m - L.last ∧ T.IsIncreasing ∧
      T.crossingParams = L.crossingParams \ {v₀} ∧
      ∀ u ∈ Icc (0 : ℝ) 1, T.y u = L.y u ∧
        (r / 8 ≤ |u - v₀| → |T.x u - m| = |L.x u - m|) ∧
        (|u - v₀| < r → T.x u - m = -(a * (r / 4 * bendWidth (4 * (u - v₀) / r)))) := by
  classical
  have hr := hlin.pos
  have hv1 := hlin.lt_one
  have hv0 := hlin.lt
  set φ : ℝ → ℝ := fun v => m - a * (r / 4 * bendWidth (4 * (v - v₀) / r))
  set f : ℝ → ℝ := fun v =>
    if |v - v₀| < r / 8 then φ v else if v < v₀ then L.x v else 2 * m - L.x v
  have hmid : ∀ v, |v - v₀| < r → f v = φ v := fun v hv => by
    simp only [f]
    split_ifs with h1 h2
    · rfl
    · simp only [φ]
      rw [cap_width_eq isCapWidth_bendWidth hr (by linarith), abs_of_neg (by linarith),
        hlin.eq v hv]
      ring
    · simp only [φ]
      rw [cap_width_eq isCapWidth_bendWidth hr (by linarith), abs_of_nonneg (by linarith),
        hlin.eq v hv]
      ring
  have hmid' : ∀ v, |v - v₀| < r → f =ᶠ[𝓝 v] φ := fun v hv => by
    filter_upwards [(show Continuous fun u : ℝ => |u - v₀| by fun_prop).continuousAt.eventually
      (gt_mem_nhds hv)] with u hu
    exact hmid u hu
  have hlow : ∀ v, v < v₀ - r / 8 → f =ᶠ[𝓝 v] L.x := fun v hv => by
    filter_upwards [gt_mem_nhds hv] with u hu
    simp only [f]
    rw [if_neg (by rw [abs_of_neg (by linarith)]; linarith), if_pos (by linarith)]
  have hhigh : ∀ v, v₀ + r / 8 < v → f =ᶠ[𝓝 v] fun u => 2 * m - L.x u := fun v hv => by
    filter_upwards [lt_mem_nhds hv] with u hu
    simp only [f]
    rw [if_neg (by rw [abs_of_pos (by linarith)]; linarith), if_neg (by linarith)]
  have hcases : ∀ v, |v - v₀| < r ∨ v < v₀ - r / 8 ∨ v₀ + r / 8 < v := fun v => by
    rcases lt_or_ge |v - v₀| r with h | h
    · exact .inl h
    · rcases abs_cases (v - v₀) with ⟨e, -⟩ | ⟨e, -⟩
      · exact .inr (.inr (by linarith))
      · exact .inr (.inl (by linarith))
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.sub (contDiff_const.mul (contDiff_const.mul
    (contDiff_bendWidth.comp (by fun_prop))))
  have hf : ∀ v, ContDiffAt ℝ ∞ f v := fun v => by
    rcases hcases v with h | h | h
    · exact hφ.contDiffAt.congr_of_eventuallyEq (hmid' v h)
    · exact L.contDiff_x.contDiffAt.congr_of_eventuallyEq (hlow v h)
    · exact (contDiff_const.sub L.contDiff_x).contDiffAt.congr_of_eventuallyEq (hhigh v h)
  have hint : ∀ v k, |v - v₀| < r → f v ≠ ((k : ℤ) : ℝ) := fun v k hv e => by
    rw [hmid v hv] at e
    simp only [φ] at e
    have h1 := bendWidth_pos (4 * (v - v₀) / r)
    have h2 : bendWidth (4 * (v - v₀) / r) < 4 + 1 / 16 := by
      refine (bendWidth_le _).trans_lt (add_lt_add_left ?_ _)
      rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        div_lt_iff₀ hr]
      linarith
    have e' : ((k - m : ℤ) : ℝ) = -(a * (r / 4 * bendWidth (4 * (v - v₀) / r))) := by
      push_cast; linarith
    have h3 : |((k - m : ℤ) : ℝ)| < 1 := by
      rw [e', abs_neg, abs_mul,
        abs_of_pos (by positivity : 0 < r / 4 * bendWidth (4 * (v - v₀) / r))]
      nlinarith [hlin.slope_small, mul_le_mul_of_nonneg_left h2.le
        (mul_nonneg (abs_nonneg a) hr.le)]
    rw [← Int.cast_abs] at h3
    have h4 : k - m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [h4, Int.cast_zero, eq_comm, neg_eq_zero] at e'
    exact mul_ne_zero hlin.slope_ne (mul_pos (by positivity) h1).ne' e'
  have hint' : ∀ v, |v - v₀| < r → ∀ k : ℤ, L.x v = k → v = v₀ := fun v hv k e => by
    rw [hlin.eq v hv] at e
    have e' : ((k - m : ℤ) : ℝ) = a * (v - v₀) := by push_cast; linarith
    have h3 : |((k - m : ℤ) : ℝ)| < 1 := by
      rw [e', abs_mul]; nlinarith [hlin.slope_small, abs_nonneg a]
    rw [← Int.cast_abs] at h3
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |k - m| < 1), Int.cast_zero, eq_comm,
      mul_eq_zero] at e'
    exact sub_eq_zero.1 (e'.resolve_left hlin.slope_ne)
  obtain ⟨T, hT1, hT2, hT⟩ := exists_of_half (a := L.first) (b := 2 * m - L.last) (f := f)
    (g := L.y) (fun v _ => hf v) (fun v _ => L.contDiff_y.contDiffAt) (by
      have h := hlow 0 (by linarith)
      filter_upwards [h, (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h] with τ h1 h2
      rw [h1, h2, L.x_neg]) (by
      have h := hhigh 1 (by linarith)
      filter_upwards [((continuous_const_add (1 : ℝ)).tendsto' 0 1 (add_zero 1)).eventually h,
        ((continuous_sub_left (1 : ℝ)).tendsto' 0 1 (sub_zero 1)).eventually h] with τ h1 h2
      rw [h1, h2, L.x_one_add]; push_cast; ring)
    (Eventually.of_forall L.y_neg) (Eventually.of_forall L.y_one_add)
    (fun v hv => .inr (hL v hv).ne') (by rw [(hlow 0 (by linarith)).deriv_eq]; exact L.deriv_zero)
    (by rw [(hhigh 1 (by linarith)).deriv_eq, deriv_const_sub]; exact neg_ne_zero.2 L.deriv_one)
    (fun v hv k hk => by
      refine ⟨?_, (hL v hv).ne'⟩
      rcases hcases v with h | h | h
      · exact absurd hk (hint v k h)
      · rw [(hlow v h).deriv_eq]
        exact (L.crossing v hv k ((hlow v h).self_of_nhds.symm.trans hk)).1
      · rw [(hhigh v h).deriv_eq, deriv_const_sub, neg_ne_zero]
        rw [(hhigh v h).self_of_nhds] at hk
        exact (L.crossing v hv (2 * m - k) (by push_cast; linarith)).1)
    (fun v hv v' hv' he _ _ => hL.strictMonoOn.injOn hv hv' he)
  refine ⟨T, hT1, hT2, fun v hv => ?_, ?_, fun u hu => ⟨(hT u hu).2.self_of_nhds, fun h => ?_,
    fun h => ?_⟩⟩
  · rw [(hT v (Ioo_subset_Icc_self hv)).2.deriv_eq]; exact hL v hv
  · ext v
    simp only [crossingParams, mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨hv, k, hk⟩
      rw [(hT v (Ioo_subset_Icc_self hv)).1.self_of_nhds] at hk
      rcases hcases v with h | h | h
      · exact absurd hk (hint v k h)
      · exact ⟨⟨hv, k, (hlow v h).self_of_nhds.symm.trans hk⟩, by linarith⟩
      · rw [(hhigh v h).self_of_nhds] at hk
        exact ⟨⟨hv, 2 * m - k, by push_cast; linarith⟩, by linarith⟩
    · rintro ⟨⟨hv, k, hk⟩, hne⟩
      refine ⟨hv, ?_⟩
      rw [(hT v (Ioo_subset_Icc_self hv)).1.self_of_nhds]
      rcases hcases v with h | h | h
      · exact absurd (hint' v h k hk) hne
      · exact ⟨k, (hlow v h).self_of_nhds.trans hk⟩
      · exact ⟨2 * m - k, (hhigh v h).self_of_nhds.trans (by push_cast; linarith)⟩
  · rw [(hT u hu).1.self_of_nhds]
    simp only [f, if_neg h.not_gt]
    split_ifs
    · rfl
    · rw [← abs_neg]; congr 1; ring
  · rw [(hT u hu).1.self_of_nhds, hmid u h]
    simp only [φ]; ring

/-- Near the parameter of a capped half the width may be changed to an increasing one without
changing the class. -/
theorem exists_capped_pair (B : LoopBand S) (hL : L.IsIncreasing) (hlin : L.IsLinearAt v₀ r a m)
    (hε : ε = 1 ∨ ε = -1) {p q : ℝ} (hq : 0 < q) (hp : 0 ≤ p) (hpq : p + q ≤ 1)
    (hside : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ ε * (p + q * v - v₀)) {c d : ℤ} {δ : ℝ} (hδ : 0 < δ)
    (hδq : q * δ < r / 64)
    (hx0 : ∀ᶠ s in 𝓝 (0 : ℝ), L.x (p - s) = 2 * c - L.x (p + s))
    (hx1 : ∀ᶠ s in 𝓝 (0 : ℝ), L.x (p + q + s) = 2 * d - L.x (p + q - s))
    (hy0 : ∀ C, IsCapWidth C → ∀ s, |s| < q * δ →
      L.y (capParam v₀ r ε C (p - s)) = L.y (capParam v₀ r ε C (p + s)))
    (hy1 : ∀ C, IsCapWidth C → ∀ s, |s| < q * δ →
      L.y (capParam v₀ r ε C (p + q + s)) = L.y (capParam v₀ r ε C (p + q - s)))
    (hd0 : deriv L.x p ≠ 0) (hd1 : deriv L.x (p + q) ≠ 0) :
    ∃ M M' : SymmetricLoop, M'.first = c ∧ M'.last = d ∧
      M.first = c ∧ (∀ v ∈ Icc (0 : ℝ) 1, M.x v = L.x (p + q * v) ∧
        M.y v = L.y (capParam v₀ r ε bendWidth (p + q * v))) ∧
      M'.IsIncreasing ∧
      M'.crossingParams = {v ∈ Ioo (0 : ℝ) 1 | p + q * v ∈ L.crossingParams} ∧
      ClassicalSkeinAlgebra.mk (M.diagram B) = ClassicalSkeinAlgebra.mk (M'.diagram B) := by
  have hev : ∀ {P : ℝ → Prop}, (∀ s, |s| < q * δ → P s) → ∀ᶠ s in 𝓝 (0 : ℝ), P s := fun h =>
    Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (mul_pos hq hδ)) fun s hs => h s (by
      simpa [Real.dist_eq] using hs)
  set σ := Real.smoothTransition
  set C : ℝ → ℝ → ℝ := fun s w => (1 - σ s) * bendWidth w + σ s * bendCap w
  have hC : ∀ s, IsCapWidth (C s) := fun s => isCapWidth_bendWidth.mix isCapWidth_bendCap
    (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  have hC0 : C 0 = bendWidth := by funext w; simp [C, σ, Real.smoothTransition.zero]
  have hC1 : C 1 = bendCap := by funext w; simp [C, σ, Real.smoothTransition.one]
  choose M hM1 hM2 hM3 hM4 hM5 using fun s => exists_capped hL hlin (hC s) hε hq hp hpq hside hx0
    hx1 (hev (hy0 _ (hC s))) (hev (hy1 _ (hC s))) hd0 hd1
  refine ⟨M 0, M 1, hM1 1, hM2 1, hM1 0, fun v hv => ⟨(hM3 0 v hv).1,
    (hM3 0 v hv).2.trans (by rw [hC0])⟩, hM5 1 hC1, hM4 1, mk_eq_of_family B M ?_ ?_⟩
  · have hx : ∀ s v, (M s).x v = (M 0).x v := fun s v => by
      obtain ⟨u, hu, k, rfl | rfl⟩ := exists_reduced v <;>
        simp only [x_add_two_mul, x_neg, (hM3 _ u hu).1, hM1, hM2]
    simp only [hx]
    exact (M 0).contDiff_x.comp contDiff_snd
  set G : ℝ × ℝ → ℝ := fun z => L.y (capParam v₀ r ε (C z.1) (p + q * z.2))
  set e := min δ (1 / 2)
  have he : 0 < e := lt_min hδ (by norm_num)
  have hYG : ∀ s, ∀ v ∈ Ioo (-e) (1 + e), (M s).y v = G (s, v) := fun s v hv => by
    have e1 : q * e ≤ q * δ := mul_le_mul_of_nonneg_left (min_le_left _ _) hq.le
    have e2 : e ≤ 1 / 2 := min_le_right _ _
    rcases lt_or_ge v 0 with h | h
    · rw [← (M s).y_neg v, (hM3 s (-v) ⟨by linarith, by linarith [hv.1]⟩).2]
      have := hy0 _ (hC s) (q * -v)
        (by rw [abs_mul, abs_of_pos hq, abs_of_pos (by linarith)]; nlinarith [hv.1])
      simp only [G]
      rw [← this]; congr 2; ring
    rcases le_or_gt v 1 with h' | h'
    · exact (hM3 s v ⟨h, h'⟩).2
    · rw [show v = 1 + (v - 1) by ring, (M s).y_one_add,
        (hM3 s (1 - (v - 1)) ⟨by linarith [hv.2], by linarith⟩).2]
      have := hy1 _ (hC s) (q * (v - 1))
        (by rw [abs_mul, abs_of_pos hq, abs_of_pos (by linarith)]; nlinarith [hv.2])
      simp only [G]
      rw [show p + q * (1 + (v - 1)) = p + q + q * (v - 1) by ring, this]
      congr 2; ring
  have hG : ∀ s, ∀ v ∈ Ioo (-e) (1 + e), ContDiffAt ℝ ∞ G (s, v) := fun s v hv => by
    have hA : Continuous fun z : ℝ × ℝ => p + q * z.2 := by fun_prop
    rcases lt_or_ge |p + q * v - v₀| (r / 8) with h | h
    · have hf : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
          L.y (v₀ + ε * (r / 4) * C z.1 (4 * (p + q * z.2 - v₀) / r)) := by
        refine L.contDiff_y.comp (contDiff_const.add (contDiff_const.mul ?_))
        exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
          (contDiff_bendWidth.comp (by fun_prop))).add
          ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
            (contDiff_bendCap.comp (by fun_prop)))
      refine hf.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [((hA.sub continuous_const).abs.continuousAt (x := (s, v))).eventually
        (gt_mem_nhds h)] with z hz
      replace hz : |p + q * z.2 - v₀| < r / 8 := hz
      show L.y (capParam v₀ r ε (C z.1) (p + q * z.2)) = _
      rw [capParam, if_pos hz]
    · have hpos : r / 16 < ε * (p + q * v - v₀) := by
        have e1 : q * e ≤ q * δ := mul_le_mul_of_nonneg_left (min_le_left _ _) hq.le
        have h0 := hside 0 (by simp)
        have h1 := hside 1 (by simp)
        rcases hε with rfl | rfl
        · rcases abs_cases (p + q * v - v₀) with ⟨w, -⟩ | ⟨w, -⟩ <;> nlinarith [hv.1, hv.2]
        · rcases abs_cases (p + q * v - v₀) with ⟨w, -⟩ | ⟨w, -⟩ <;> nlinarith [hv.1, hv.2]
      refine (L.contDiff_y.comp (show ContDiff ℝ ∞ fun z : ℝ × ℝ => p + q * z.2 by fun_prop)
        ).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [((continuous_const.mul (hA.sub continuous_const)).continuousAt
        (x := (s, v))).eventually (lt_mem_nhds hpos)] with z hz
      have hr := hlin.pos
      show L.y (capParam v₀ r ε (C z.1) (p + q * z.2)) = L.y (p + q * z.2)
      rw [capParam_near (hC z.1) hr hε (le_of_lt (lt_trans (by positivity) hz)), if_neg]
      rcases hε with rfl | rfl
      · simp at hz; rw [not_lt]; exact le_trans (by linarith) (le_abs_self _)
      · simp at hz; rw [not_lt]; exact le_trans (by linarith) (neg_le_abs _)
  refine contDiff_iff_contDiffAt.2 fun ⟨s, v⟩ => ?_
  obtain ⟨u, hu, k, hk⟩ := exists_reduced v
  have hu' : u ∈ Ioo (-e) (1 + e) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rcases hk with hk | hk
  · have hG' : ContDiffAt ℝ ∞ G (s, v - 2 * k) := by
      rw [show v - 2 * (k : ℝ) = u by linarith]; exact hG s u hu'
    refine (ContDiffAt.comp (f := fun z : ℝ × ℝ => (z.1, z.2 - 2 * k)) (s, v) hG'
      (by fun_prop)).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_snd.sub continuous_const).continuousAt (x := (s, v))).eventually
      (Ioo_mem_nhds (show -e < v - 2 * (k : ℝ) by linarith [hu'.1])
        (show v - 2 * (k : ℝ) < 1 + e by linarith [hu'.2]))] with z hz
    simp only [Pi.sub_apply] at hz
    rw [Function.comp_apply, ← hYG _ _ hz]
    have := (M z.1).y_add_two_mul (z.2 - 2 * k) k
    rwa [sub_add_cancel] at this
  · have hG' : ContDiffAt ℝ ∞ G (s, 2 * k - v) := by
      rw [show 2 * (k : ℝ) - v = u by linarith]; exact hG s u hu'
    refine (ContDiffAt.comp (f := fun z : ℝ × ℝ => (z.1, 2 * k - z.2)) (s, v) hG'
      (by fun_prop)).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_const.sub continuous_snd).continuousAt (x := (s, v))).eventually
      (Ioo_mem_nhds (show -e < 2 * (k : ℝ) - v by linarith [hu'.1])
        (show 2 * (k : ℝ) - v < 1 + e by linarith [hu'.2]))] with z hz
    simp only [Pi.sub_apply] at hz
    rw [Function.comp_apply, ← hYG _ _ hz, show 2 * (k : ℝ) - z.2 = -(z.2 - 2 * k) by ring,
      (M z.1).y_neg]
    have := (M z.1).y_add_two_mul (z.2 - 2 * k) k
    rwa [sub_add_cancel] at this

end Canon.MarkedSurface.SymmetricLoop

end
