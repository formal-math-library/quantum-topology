import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SmoothedFamily
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BridgeLift
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Shrinking a curve that bounds a disc through bridge loops

A simple closed curve that bounds a disc, run quickly through one arc, is deformed across the
disc into any neighbourhood of one of its points. The short arc stays fixed and the rest is
pulled to a chord of the disc, so each loop of the deformation separates the pairs of parameters
`t` and `1/2 - t`: one of them is on the fixed arc, and the other never meets it.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology Real

namespace Canon

namespace SimpleClosedCurve

/-- A step in concentrating the parameters near the integers. -/
def concentrate (t : ℝ) : ℝ := t - 9 / 10 * Real.sin (2 * π * t) / (2 * π)

/-- The derivative of a concentrating step. -/
lemma hasDerivAt_concentrate (t : ℝ) :
    HasDerivAt concentrate (1 - 9 / 10 * Real.cos (2 * π * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  refine ((hasDerivAt_id' t).sub ((h1.sin.const_mul (9 / 10)).div_const (2 * π))).congr_deriv ?_
  field_simp

/-- A concentrating step is increasing. -/
lemma strictMono_concentrate : StrictMono concentrate :=
  strictMono_of_hasDerivAt_pos hasDerivAt_concentrate fun t => by
    linarith [Real.cos_le_one (2 * π * t)]

/-- A concentrating step commutes with periods. -/
lemma concentrate_add_one (t : ℝ) : concentrate (t + 1) = concentrate t + 1 := by
  rw [concentrate, concentrate, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring,
    Real.sin_add_two_pi]
  ring

/-- A concentrating step is odd. -/
lemma concentrate_neg (t : ℝ) : concentrate (-t) = -concentrate t := by
  rw [concentrate, concentrate, mul_neg, Real.sin_neg]
  ring

/-- A change of parameter may bring three quarters of the period as near to zero as desired. -/
lemma exists_concentrate {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ : ℝ → ℝ, IsParameterChange μ ∧ (∀ t, 0 < deriv μ t) ∧ (∀ t, μ (t + 1) = μ t + 1) ∧
      ∀ t ∈ Icc (-(3 / 8) : ℝ) (3 / 8), |μ t| ≤ δ := by
  have hsmooth : ContDiff ℝ ∞ concentrate := by unfold concentrate; fun_prop
  have hit : ∀ n : ℕ, ContDiff ℝ ∞ concentrate^[n] ∧ (∀ t, 0 < deriv concentrate^[n] t) ∧
      (∀ t, concentrate^[n] (t + 1) = concentrate^[n] t + 1) ∧
      ∀ t, concentrate^[n] (-t) = -concentrate^[n] t := by
    intro n
    induction n with
    | zero => exact ⟨contDiff_id, fun t => by simp, fun t => rfl, fun t => rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      simp only [iterate_succ']
      refine ⟨hsmooth.comp h1, fun t => ?_, fun t => ?_, fun t => ?_⟩
      · rw [((hasDerivAt_concentrate _).comp t (h1.differentiable (by simp) t).hasDerivAt).deriv]
        exact mul_pos (by linarith [Real.cos_le_one (2 * π * concentrate^[n] t)]) (h2 t)
      · simp only [comp_apply, h3 t, concentrate_add_one]
      · simp only [comp_apply, h4 t, concentrate_neg]
  have hc0 : concentrate 0 = 0 := by simp [concentrate]
  have hle : ∀ x ∈ Icc (0 : ℝ) (1 / 2), concentrate x ≤ x := fun x hx => by
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * x)
      (mul_nonneg (by positivity) hx.1) (by nlinarith [Real.pi_pos, hx.2])
    rw [concentrate]
    linarith [show 0 ≤ 9 / 10 * Real.sin (2 * π * x) / (2 * π) by positivity]
  set a : ℕ → ℝ := fun n => concentrate^[n] (3 / 8) with ha
  have hmem : ∀ n, a n ∈ Icc (0 : ℝ) (3 / 8) := fun n => by
    induction n with
    | zero => norm_num [ha]
    | succ n ih =>
      simp only [ha, iterate_succ_apply'] at ih ⊢
      refine ⟨?_, (hle _ ⟨ih.1, by linarith [ih.2]⟩).trans ih.2⟩
      have := strictMono_concentrate.monotone ih.1
      rwa [hc0] at this
  have hanti : Antitone a := antitone_nat_of_succ_le fun n => by
    simp only [ha, iterate_succ_apply']
    exact hle _ ⟨(hmem n).1, by have := (hmem n).2; simp only [ha] at this; linarith⟩
  have hlim := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩
  set L := ⨅ n, a n
  have hfix : concentrate L = L :=
    isFixedPt_of_tendsto_iterate hlim hsmooth.continuous.continuousAt
  have hL : L = 0 := by
    have h0 : 0 ≤ L := le_ciInf fun n => (hmem n).1
    have h1 : L ≤ 3 / 8 := (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩ 0).trans (hmem 0).2
    rcases h0.eq_or_lt with h | h
    · exact h.symm
    · have := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * L) (by positivity)
        (by nlinarith [Real.pi_pos])
      rw [concentrate] at hfix
      have : 0 < 9 / 10 * Real.sin (2 * π * L) / (2 * π) := by positivity
      linarith
  rw [hL] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const hδ).exists
  obtain ⟨h1, h2, h3, h4⟩ := hit n
  refine ⟨concentrate^[n], ⟨h1, fun t => (h2 t).ne', 1, .inl rfl, fun t => by
    simpa using h3 t⟩, h2, h3, fun t ht => ?_⟩
  have hmono := (strictMono_concentrate.iterate n).monotone
  refine abs_le.2 ⟨?_, (hmono ht.2).trans hn⟩
  have := hmono ht.1
  rw [h4] at this
  linarith

end SimpleClosedCurve

namespace Skein

/-- The parameters near a whole number are those with a large cosine. -/
lemma lt_cos_turn_iff {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) (t : ℝ) :
    Real.cos (2 * π * θ) < Real.cos (2 * π * t) ↔ Int.fract t < θ ∨ 1 - θ < Int.fract t := by
  have hu : Real.cos (2 * π * t) = Real.cos (2 * π * Int.fract t) := by
    rw [show 2 * π * Int.fract t = 2 * π * t - ⌊t⌋ * (2 * π) by rw [Int.fract]; ring,
      Real.cos_sub_int_mul_two_pi]
  rw [hu]
  set u := Int.fract t
  have hu0 : 0 ≤ u := Int.fract_nonneg t
  have hu1 : u < 1 := Int.fract_lt_one t
  have key : ∀ x, x ∈ Icc (0 : ℝ) (1 / 2) →
      (Real.cos (2 * π * θ) < Real.cos (2 * π * x) ↔ x < θ) := fun x hx => by
    rw [Real.strictAntiOn_cos.lt_iff_gt ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨mul_nonneg (by positivity) hx.1, by nlinarith [Real.pi_pos, hx.2]⟩]
    exact mul_lt_mul_iff_of_pos_left (by positivity)
  rcases le_total u (1 / 2) with h | h
  · rw [key u ⟨hu0, h⟩]
    exact ⟨.inl, fun h' => h'.elim id fun h'' => by linarith⟩
  · rw [show Real.cos (2 * π * u) = Real.cos (2 * π * (1 - u)) by
      rw [show 2 * π * (1 - u) = 2 * π - 2 * π * u by ring, Real.cos_two_pi_sub],
      key (1 - u) ⟨by linarith, by linarith⟩]
    exact ⟨fun h' => .inr (by linarith), fun h' => h'.elim (fun h'' => by linarith)
      fun h'' => by linarith⟩

/-- The cosine is negative in the middle half of a turn. -/
lemma cos_turn_neg {t : ℝ} (h0 : 1 / 4 < t) (h1 : t < 3 / 4) : Real.cos (2 * π * t) < 0 :=
  Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

end Skein

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- A curve that bounds a disc, with a suitable parameter, shrinks through bridge loops into any
neighbourhood of its initial point. -/
theorem SimpleClosedCurve.exists_shrinkingLoop (c : SimpleClosedCurve I F) (hc : c.BoundsDisc)
    {box : Set F} (hbox : box ∈ 𝓝 (c 0)) :
    ∃ (μ : ℝ → ℝ) (Γ : ℝ × ℝ → F), IsParameterChange μ ∧ (∀ t, 0 < deriv μ t) ∧
      (∀ t, μ (t + 1) = μ t + 1) ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ Γ ∧
      (∀ r, Periodic (fun t => Γ (r, t)) 1) ∧ (∀ t, Γ (0, t) = c (μ t)) ∧
      (∀ r, IsBridgeLoop I fun t => Γ (r, t)) ∧ ∀ t, Γ (1, t) ∈ box := by
  classical
  obtain ⟨f, hf, hrim⟩ := hc
  have hrange : ∀ t, c t ∈ Set.range f := fun t => by
    have : c t ∈ c.range := ⟨t, rfl⟩
    rw [← hrim] at this
    exact image_subset_range _ _ this
  set G₀ : ℝ → closedBall (0 : ℂ) 1 := fun t => hf.toHomeomorph.symm ⟨c t, hrange t⟩
  have hfG₀ : ∀ t, f (G₀ t) = c t := fun t =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply _)
  have hG₀c : Continuous G₀ :=
    hf.toHomeomorph.symm.continuous.comp (c.contMDiff_toFun.continuous.subtype_mk _)
  have hnorm : ∀ t, ‖(G₀ t : ℂ)‖ = 1 := fun t => by
    have : c t ∈ c.range := ⟨t, rfl⟩
    rw [← hrim] at this
    obtain ⟨z, hz, hzt⟩ := this
    rw [← hfG₀ t] at hzt
    rw [← hf.injective hzt]
    exact hz
  -- the small disc about the initial point
  obtain ⟨ε, hε, hεbox⟩ := Metric.mem_nhds_iff.1
    (hf.continuous.continuousAt.preimage_mem_nhds (show interior box ∈ 𝓝 (f (G₀ 0)) by
      rw [hfG₀]; exact interior_mem_nhds.2 hbox))
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 hG₀c.continuousAt ε hε
  obtain ⟨μ, hμ, hμd, hμ1, hμs⟩ := exists_concentrate (half_pos hδ)
  set c' := c.reparam μ hμ
  set g : ℝ → ℂ := fun t => (G₀ (μ t) : ℂ) with hg
  have hgc : Continuous g := continuous_subtype_val.comp (hG₀c.comp hμ.contDiff.continuous)
  have hgper : Periodic g 1 := fun t => congrArg Subtype.val (hf.injective (by
    rw [hfG₀, hfG₀, hμ1]; exact c.periodic _))
  have hg1 : ∀ t, ‖g t‖ = 1 := fun t => hnorm _
  have hgD : ∀ t, g t ∈ closedBall (0 : ℂ) 1 := fun t => (G₀ (μ t)).2
  have hgball : ∀ u ∈ Icc (-(3 / 8) : ℝ) (3 / 8), g u ∈ ball (G₀ 0 : ℂ) ε := fun u hu => by
    have := hμs u hu
    exact hδε (show dist (μ u) 0 < δ by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
  -- the chord
  let l : ℝ → ℝ := fun u => max 0 (min 1 (4 * (u - 3 / 8)))
  have hl : ∀ u, l u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let chord : ℝ → ℂ := fun u => (1 - l u) • g (min u (3 / 8)) + l u • g (max u (5 / 8))
  have hchord : Continuous chord := by fun_prop
  have hchord01 : chord 0 = chord 1 := by
    have h := hgper 0
    rw [zero_add] at h
    simp only [chord, l]
    norm_num [h]
  let G₁ : ℝ → ℂ := fun t => chord (Int.fract t)
  have hG₁c : Continuous G₁ := hchord.continuousOn.comp_fract'' hchord01
  have hG₁D : ∀ t, G₁ t ∈ closedBall (0 : ℂ) 1 := fun t =>
    convex_closedBall _ _ (hgD _) (hgD _) (sub_nonneg.2 (hl _).2) (hl _).1 (sub_add_cancel _ _)
  have hG₁box : ∀ t, G₁ t ∈ ball (G₀ 0 : ℂ) ε := fun t => by
    have hu0 := Int.fract_nonneg t
    have hu1 := (Int.fract_lt_one t).le
    refine convex_ball _ _ (hgball _ ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩)
      ?_ (sub_nonneg.2 (hl _).2) (hl _).1 (sub_add_cancel _ _)
    rw [← hgper.sub_eq]
    exact hgball _ ⟨by linarith [le_max_right (Int.fract t) (5 / 8 : ℝ)],
      by linarith [max_le hu1 (show (5 / 8 : ℝ) ≤ 1 by norm_num)]⟩
  have hG₁band : ∀ t, Real.cos (2 * π * (3 / 8)) < Real.cos (2 * π * t) → G₁ t = g t :=
      fun t ht => by
    have hgt : g (Int.fract t) = g t := by
      rw [Int.fract]; simpa using hgper.sub_int_mul_eq ⌊t⌋ (x := t)
    rw [← hgt]
    simp only [G₁, chord, l]
    rcases (lt_cos_turn_iff (by norm_num) (by norm_num) t).1 ht with h | h
    · rw [max_eq_left (a := (0 : ℝ)) (by rw [min_le_iff]; exact .inr (by linarith)),
        min_eq_left h.le, sub_zero, one_smul, zero_smul, add_zero]
    · rw [min_eq_left (a := (1 : ℝ)) (by linarith), max_eq_right (a := (0 : ℝ)) zero_le_one,
        max_eq_left (by linarith), sub_self, zero_smul, one_smul, zero_add]
  -- the deformation across the disc
  let a : ℝ → ℝ := fun r => max 0 (min 1 (5 / 3 * (r - 1 / 5)))
  have ha : ∀ r, a r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let w : ℝ × ℝ → closedBall (0 : ℂ) 1 := fun q => ⟨(1 - a q.1) • g q.2 + a q.1 • G₁ q.2,
    convex_closedBall _ _ (hgD _) (hG₁D _) (sub_nonneg.2 (ha _).2) (ha _).1 (sub_add_cancel _ _)⟩
  let Γ : C(ℝ × ℝ, F) := ⟨fun q => f (w q),
    hf.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hΓper : ∀ r, Periodic (fun t => Γ (r, t)) 1 := fun r t => congrArg f (Subtype.ext (by
    simp only [w, hgper t, G₁, Int.fract_add_one]))
  let V : Set (ℝ × ℝ) :=
    {q | q.1 < 1 / 5} ∪ {q | Real.cos (2 * π * (3 / 8)) < Real.cos (2 * π * q.2)}
  have hV : IsOpen V := (isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt continuous_const (by fun_prop))
  have hΓV : ∀ q ∈ V, Γ q = c' q.2 := fun q hq => by
    refine Eq.trans (congrArg f (Subtype.ext ?_)) (hfG₀ (μ q.2))
    rcases hq with h | h
    · simp only [w, a]
      rw [max_eq_left (by rw [min_le_iff]; exact .inr (by linarith [show q.1 < 1 / 5 from h])),
        sub_zero, one_smul, zero_smul, add_zero]
    · simp only [w, hG₁band _ h, ← add_smul, sub_add_cancel, one_smul, hg]
  let Z : Set (ℝ × ℝ) :=
    {q | q.1 ≤ 1 / 10} ∪ {q | Real.cos (2 * π * (11 / 32)) ≤ Real.cos (2 * π * q.2)}
  have hcosfract : ∀ t, Real.cos (2 * π * Int.fract t) = Real.cos (2 * π * t) := fun t => by
    rw [show 2 * π * Int.fract t = 2 * π * t - ⌊t⌋ * (2 * π) by rw [Int.fract]; ring,
      Real.cos_sub_int_mul_two_pi]
  have hanti : ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ 1 / 2 →
      Real.cos (2 * π * y) < Real.cos (2 * π * x) := fun {x y} hx hxy hy =>
    Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨mul_nonneg (by positivity) (by linarith), by nlinarith [Real.pi_pos]⟩
      (mul_lt_mul_of_pos_left hxy (by positivity))
  have hsep : ∀ x y, c' x = c' y → Real.cos (2 * π * x) = Real.cos (2 * π * y) := fun x y h => by
    obtain ⟨k, rfl⟩ := c'.injective_mod x y h
    rw [show 2 * π * (x + k) = 2 * π * x + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi]
  have hrefl : ∀ x, Real.cos (2 * π * (1 / 2 - x)) = -Real.cos (2 * π * x) := fun x => by
    rw [show 2 * π * (1 / 2 - x) = π - 2 * π * x by ring, Real.cos_pi_sub]
  let O : Set ((ℝ × ℝ) × F) :=
    {q | Real.cos (2 * π * (5 / 16)) < Real.cos (2 * π * q.1.2) ∨ q.2 ≠ c' (1 / 2 - q.1.2)} ∩
      {q | q.1.1 < 9 / 10 ∨ q.2 ∈ interior box}
  have hO : IsOpen O := by
    have h12 : Continuous fun q : (ℝ × ℝ) × F => q.1.2 := continuous_snd.comp continuous_fst
    exact ((isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_const.mul h12))).union
      (isOpen_ne_fun continuous_snd (c'.contMDiff_toFun.continuous.comp
        (continuous_const.sub h12)))).inter
      ((isOpen_lt (continuous_fst.comp continuous_fst) continuous_const).union
        (isOpen_interior.preimage continuous_snd))
  -- a point of the rim is no combination of others
  have hne : ∀ {x y z : ℂ} {r : ℝ}, x ∈ closedBall (0 : ℂ) 1 → y ∈ closedBall (0 : ℂ) 1 →
      ‖z‖ = 1 → x ≠ z → y ≠ z → r ∈ Icc (0 : ℝ) 1 → (1 - r) • x + r • y ≠ z := by
    intro x y z r hx hy hz hxz hyz hr he
    rcases hr.1.eq_or_lt with h | h
    · simp [← h] at he; exact hxz he
    rcases hr.2.eq_or_lt with h' | h'
    · simp [h'] at he; exact hyz he
    by_cases hxy : x = y
    · rw [hxy, ← add_smul, sub_add_cancel, one_smul] at he; exact hyz he
    have := combo_mem_ball_of_ne hx hy hxy (sub_pos.2 h') h (sub_add_cancel _ _)
    rw [he, mem_ball_zero_iff, hz] at this
    exact this.false
  have hgne : ∀ {x y : ℝ}, Real.cos (2 * π * x) < 0 → 0 < Real.cos (2 * π * y) → g x ≠ g y := by
    intro x y hx hy he
    have := hsep x y ((hfG₀ (μ x)).symm.trans ((congrArg f (Subtype.ext he)).trans (hfG₀ (μ y))))
    linarith
  have hΓO : ∀ q, (q, Γ q) ∈ O := fun q => by
    refine ⟨?_, ?_⟩
    · refine or_iff_not_imp_left.2 fun hq => ?_
      have hu := not_or.1 (mt (lt_cos_turn_iff (θ := 5 / 16) (by norm_num) (by norm_num) q.2).2 hq)
      have hu1 := not_lt.1 hu.1
      have hu2 := not_lt.1 hu.2
      have hneg : Real.cos (2 * π * q.2) < 0 := by
        rw [← hcosfract]; exact cos_turn_neg (by linarith) (by linarith)
      have hv : 0 < Real.cos (2 * π * (1 / 2 - q.2)) := by rw [hrefl]; linarith
      intro he
      have hmin : Real.cos (2 * π * min (Int.fract q.2) (3 / 8)) < 0 :=
        cos_turn_neg (lt_min (by linarith) (by norm_num))
          (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
      have hmax : Real.cos (2 * π * max (Int.fract q.2) (5 / 8)) < 0 :=
        cos_turn_neg (lt_max_of_lt_left (by linarith)) (max_lt (by linarith) (by norm_num))
      refine hne (hgD _) (hG₁D _) (hg1 _) (hgne hneg hv)
        (hne (hgD _) (hgD _) (hg1 _) (hgne hmin hv) (hgne hmax hv) (hl _)) (ha q.1) ?_
      exact congrArg Subtype.val (hf.injective (he.trans (hfG₀ (μ (1 / 2 - q.2))).symm))
    · refine or_iff_not_imp_left.2 fun hq => ?_
      have hq' : (9 / 10 : ℝ) ≤ q.1 := not_lt.1 hq
      refine hεbox (a := w q) ?_
      rw [Metric.mem_ball, Subtype.dist_eq]
      simp only [w, a]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, sub_self, zero_smul, one_smul,
        zero_add]
      exact hG₁box q.2
  obtain ⟨S, -, hSper, hSZ, hSO, hSV, hSsm⟩ := exists_smoothed_family_rel (I := I) Γ hΓper
    ((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const (by fun_prop)) : IsClosed Z) hV
    (fun q hq => hq.imp (fun h => show q.1 < 1 / 5 by linarith [show q.1 ≤ 1 / 10 from h])
      fun h => lt_of_lt_of_le (hanti (by norm_num) (by norm_num) (by norm_num)) h)
    (fun q => by simp only [mem_union, mem_ofPred_eq, hcosfract])
    (fun q hq => ((c'.contMDiff_toFun.comp contDiff_snd.contMDiff) q).congr_of_eventuallyEq
      (eventually_of_mem (hV.mem_nhds hq) hΓV)) hO hΓO (-(1 / 2)) 2
  have hχ : ∀ r, Real.smoothTransition r ∈ Icc (-(1 / 2) : ℝ) 2 := fun r =>
    ⟨by linarith [Real.smoothTransition.nonneg r], by linarith [Real.smoothTransition.le_one r]⟩
  -- the avoidance at every parameter
  have hSO' : ∀ r t, ((Real.smoothTransition r, t), S (Real.smoothTransition r, t)) ∈ O :=
      fun r t => by
    have h := hSO (Real.smoothTransition r, Int.fract t)
      ⟨hχ r, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have he : S (Real.smoothTransition r, Int.fract t) = S (Real.smoothTransition r, t) := by
      rw [Int.fract]; simpa using (hSper _).sub_int_mul_eq ⌊t⌋ (x := t)
    have hc'' : c' (1 / 2 - Int.fract t) = c' (1 / 2 - t) := by
      rw [Int.fract, show 1 / 2 - (t - (⌊t⌋ : ℝ)) = 1 / 2 - t + ⌊t⌋ * 1 by ring]
      exact c'.periodic.int_mul _ _
    simpa only [O, mem_inter_iff, mem_ofPred_eq, he, hc'', hcosfract] using h
  have hband : ∀ r t, Real.cos (2 * π * (11 / 32)) ≤ Real.cos (2 * π * t) →
      S (r, t) = c' t := fun r t ht => by
    rw [hSZ (r, t) (.inr ht)]
    exact hΓV _ (.inr (lt_of_lt_of_le (hanti (by norm_num) (by norm_num) (by norm_num)) ht))
  refine ⟨μ, fun q => S (Real.smoothTransition q.1, q.2), hμ, hμd, hμ1, fun q => ?_,
    fun r t => hSper _ t, fun t => ?_, fun r => ⟨?_, fun t ht => ?_⟩, fun t => ?_⟩
  · exact (hSsm _ (hχ q.1)).comp q
      (((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff q)
  · show S (Real.smoothTransition 0, t) = c (μ t)
    rw [Real.smoothTransition.zero, hSZ _ (.inl (by norm_num))]
    exact hΓV _ (.inl (by norm_num))
  · have h11 : Real.cos (2 * π * (11 / 32)) < 0 := cos_turn_neg (by norm_num) (by norm_num)
    have key : ∀ t, 0 < Real.cos (2 * π * t) →
        S (Real.smoothTransition r, t) ≠ S (Real.smoothTransition r, 1 / 2 - t) := by
      intro t ht he
      rw [hband _ t (by linarith)] at he
      have hn := hrefl t
      by_cases hz : Real.cos (2 * π * (11 / 32)) ≤ Real.cos (2 * π * (1 / 2 - t))
      · rw [hband _ _ hz] at he
        linarith [hsep _ _ he]
      · rcases (hSO' r (1 / 2 - t)).1 with h | h
        · exact hz (le_of_lt ((hanti (by norm_num) (by norm_num) (by norm_num)).trans h))
        · exact h (by simpa using he.symm)
    intro t ht
    rcases lt_or_gt_of_ne ht with h | h
    · exact fun he => key (1 / 2 - t) (by rw [hrefl]; linarith) (by
        rw [sub_sub_cancel]; exact he.symm)
    · exact key t h
  · have hev : (fun u => S (Real.smoothTransition r, u)) =ᶠ[𝓝 t] c'.toFun := by
      have ho : IsOpen {u : ℝ | Real.cos (2 * π * (11 / 32)) < Real.cos (2 * π * u)} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds (show Real.cos (2 * π * (11 / 32)) < Real.cos (2 * π * t) by
        rw [ht]; exact cos_turn_neg (by norm_num) (by norm_num))] with u hu
      exact hband _ u (le_of_lt hu)
    intro h0
    apply c'.immersion t
    rw [← hev.mfderiv_eq]
    exact h0
  · refine interior_subset ?_
    rcases (hSO' 1 t).2 with h | h
    · norm_num [Real.smoothTransition.one] at h
    · exact h

end Canon
