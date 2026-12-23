import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Order.Compact

/-!
# Collapsing an arc of the circle

A closed disc with a closed arc of its circle shrunk to a point is a closed disc.

## Main results

* `Canon.exists_collapse_arc`
-/

noncomputable section

open Set Filter Complex Metric
open scoped Topology Real

namespace Canon

namespace ArcCollapse

variable (a b : ℝ)

/-- The length of the part of `[a, b]` up to `θ`. -/
def swept (θ : ℝ) : ℝ := max 0 (min (θ - a) (b - a))

/-- The monotone map of `[-π, π]` onto itself that is constant exactly on `[a, b]`. -/
def press (θ : ℝ) : ℝ := -π + (θ + π - swept a b θ) * (2 * π / (2 * π - (b - a)))

/-- The angle to which `θ` is moved at distance `r` from the centre. -/
def angle (r θ : ℝ) : ℝ := θ + max 0 (2 * r - 1) * (press a b θ - θ)

/-- The collapse: each circle is turned by `angle`. -/
def collapse (z : ℂ) : ℂ :=
  z * exp ((max 0 (2 * ‖z‖ - 1) * (press a b (arg z) - arg z) : ℝ) * I)

variable {a b} (ha : -π < a) (hab : a ≤ b) (hb : b < π)

include ha hab hb

omit ha hb in
lemma sub_swept_le {θ θ' : ℝ} (h : θ ≤ θ') : θ - swept a b θ ≤ θ' - swept a b θ' := by
  simp only [swept, max_def, min_def]
  split_ifs <;> linarith

omit ha hb in
lemma mem_Icc_of_sub_swept_eq {θ θ' : ℝ} (h : θ < θ')
    (e : θ - swept a b θ = θ' - swept a b θ') : θ ∈ Icc a b ∧ θ' ∈ Icc a b := by
  simp only [swept, max_def, min_def] at e
  split_ifs at e <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

omit hab in
lemma slope_pos : 0 < 2 * π / (2 * π - (b - a)) :=
  div_pos (by positivity) (by linarith)

lemma press_le {θ θ' : ℝ} (h : θ ≤ θ') : press a b θ ≤ press a b θ' := by
  have := sub_swept_le hab h
  have := slope_pos ha hb
  simp only [press]
  nlinarith

omit hab hb in
lemma press_neg_pi : press a b (-π) = -π := by
  have : swept a b (-π) = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
  simp [press, this]

lemma press_pi : press a b π = π := by
  have : swept a b π = b - a := by
    rw [swept, min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [press, this, show π + π - (b - a) = 2 * π - (b - a) by ring, mul_div_assoc',
    mul_div_cancel_left₀ _ (by linarith)]
  ring

lemma angle_lt {r θ θ' : ℝ} (hr : r ≤ 1) (h : θ < θ')
    (hne : r < 1 ∨ ¬(θ ∈ Icc a b ∧ θ' ∈ Icc a b)) : angle a b r θ < angle a b r θ' := by
  have h0 : 0 ≤ max 0 (2 * r - 1) := le_max_left _ _
  have h1 : max 0 (2 * r - 1) ≤ 1 := max_le zero_le_one (by linarith)
  have hp := press_le ha hab hb h.le
  simp only [angle]
  rcases hne with hr' | hm
  · have : max 0 (2 * r - 1) < 1 := max_lt zero_lt_one (by linarith)
    nlinarith
  · have hs := sub_swept_le hab h.le
    have hne' : θ - swept a b θ ≠ θ' - swept a b θ' := fun e =>
      hm (mem_Icc_of_sub_swept_eq hab h e)
    have hlt : press a b θ < press a b θ' := by
      have := slope_pos ha hb
      have := hs.lt_of_ne hne'
      simp only [press]
      nlinarith
    rcases h1.lt_or_eq with h2 | h2
    · nlinarith
    · rw [h2]; linarith

omit ha hab hb in
lemma continuous_press : Continuous (press a b) := by unfold press swept; fun_prop

omit ha hab hb in
lemma continuous_angle (r : ℝ) : Continuous (angle a b r) := by unfold angle press swept; fun_prop

lemma continuous_collapse : Continuous (collapse a b) := by
  set e : ℝ → ℝ := fun θ => press a b θ - θ
  have he : e (-π) = e (-π + 2 * π) := by
    rw [show (-π : ℝ) + 2 * π = π by ring]
    simp [e, press_neg_pi ha, press_pi ha hab hb]
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hc : Continuous (AddCircle.liftIco (2 * π) (-π) e) :=
    AddCircle.liftIco_continuous he ((continuous_press.sub continuous_id).continuousOn)
  have heq : ∀ z : ℂ, AddCircle.liftIco (2 * π) (-π) e (arg z : Real.Angle) = e (arg z) := by
    intro z
    rcases (arg_le_pi z).lt_or_eq with h | h
    · exact AddCircle.liftIco_coe_apply ⟨(neg_pi_lt_arg z).le, by linarith⟩
    · rw [h, show ((π : ℝ) : Real.Angle) = ((-π : ℝ) : Real.Angle) from
          Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨1, by push_cast; ring⟩]
      refine (AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith [Real.pi_pos]⟩).trans ?_
      rw [he, show (-π : ℝ) + 2 * π = π by ring]
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine continuousAt_id.congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with w hw
    rw [mem_ball_zero_iff] at hw
    simp [collapse, max_eq_left (show 2 * ‖w‖ - 1 ≤ 0 by linarith)]
  · have h1 : ContinuousAt (fun w : ℂ => e (arg w)) z :=
      (hc.continuousAt.comp (continuousAt_arg_coe_angle hz)).congr (.of_forall heq)
    have h2 : ContinuousAt (fun w : ℂ => max 0 (2 * ‖w‖ - 1)) z := by fun_prop
    exact continuousAt_id.mul
      ((continuous_ofReal.continuousAt.comp (h2.mul h1)).mul continuousAt_const).cexp

omit ha hab hb in
lemma norm_collapse (z : ℂ) : ‖collapse a b z‖ = ‖z‖ := by
  rw [collapse, norm_mul, norm_exp_ofReal_mul_I, mul_one]

omit ha hab hb in
lemma collapse_polar (z : ℂ) :
    collapse a b z = ‖z‖ * (cos (angle a b ‖z‖ (arg z)) + sin (angle a b ‖z‖ (arg z)) * I) := by
  conv_lhs => rw [collapse]; arg 1; rw [← norm_mul_exp_arg_mul_I z]
  rw [mul_assoc, ← exp_add, ← exp_mul_I]
  congr 2
  simp only [angle]
  push_cast
  ring

lemma angle_mem {r θ : ℝ} (hr : r ≤ 1) (hθ : θ ∈ Ioc (-π) π) :
    angle a b r θ ∈ Ioc (-π) π := by
  have e0 : angle a b r (-π) = -π := by simp [angle, press_neg_pi ha]
  have e1 : angle a b r π = π := by simp [angle, press_pi ha hab hb]
  refine ⟨e0.ge.trans_lt (angle_lt ha hab hb hr hθ.1 (.inr fun h => ?_)), ?_⟩
  · linarith [h.1.1]
  · rcases hθ.2.lt_or_eq with h | h
    · exact (angle_lt ha hab hb hr h (.inr fun h' => by linarith [h'.2.2])).le.trans e1.le
    · rw [h, e1]

lemma arg_collapse {z : ℂ} (hz : z ≠ 0) (h1 : ‖z‖ ≤ 1) :
    arg (collapse a b z) = angle a b ‖z‖ (arg z) := by
  rw [collapse_polar]
  exact arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hz)
    (angle_mem ha hab hb h1 ⟨neg_pi_lt_arg z, arg_le_pi z⟩)

/-- Two points with one image lie on the arc, or are equal. -/
lemma collapse_eq {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : collapse a b z = collapse a b w) :
    z = w ∨ (‖z‖ = 1 ∧ ‖w‖ = 1 ∧ arg z ∈ Icc a b ∧ arg w ∈ Icc a b) := by
  have hr : ‖z‖ = ‖w‖ := by rw [← norm_collapse (a := a) (b := b) z, h, norm_collapse]
  rcases eq_or_ne z 0 with rfl | hz0
  · exact .inl (norm_eq_zero.1 (by rw [← hr, norm_zero])).symm
  have hw0 : w ≠ 0 := fun e => hz0 (norm_eq_zero.1 (by rw [hr, e, norm_zero]))
  have he : angle a b ‖z‖ (arg z) = angle a b ‖z‖ (arg w) := by
    rw [← arg_collapse ha hab hb hz0 hz, h, arg_collapse ha hab hb hw0 hw, hr]
  by_contra hne
  push Not at hne
  have hθ : arg z ≠ arg w := fun e => hne.1 (ext_norm_arg hr e)
  have hm : ¬(‖z‖ < 1 ∨ ¬(arg z ∈ Icc a b ∧ arg w ∈ Icc a b)) := fun hc => by
    rcases hθ.lt_or_gt with l | l
    · exact (angle_lt ha hab hb hz l hc).ne he
    · exact (angle_lt ha hab hb hz l (hc.imp_right fun hn hh => hn ⟨hh.2, hh.1⟩)).ne he.symm
  push Not at hm
  have h1 : ‖z‖ = 1 := le_antisymm hz hm.1
  exact hne.2 h1 (hr ▸ h1) hm.2.1 hm.2.2

omit ha hb in
lemma collapse_arc {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hza : arg z ∈ Icc a b)
    (hwa : arg w ∈ Icc a b) : collapse a b z = collapse a b w := by
  have key : ∀ θ ∈ Icc a b, angle a b 1 θ = press a b a := fun θ hθ => by
    have h1 : swept a b θ = θ - a := by
      rw [swept, min_eq_left (by linarith [hθ.2]), max_eq_right (by linarith [hθ.1])]
    have h2 : swept a b a = 0 := by rw [swept, sub_self, min_eq_left (by linarith), max_self]
    norm_num [angle, press, h1, h2]
    exact .inl (add_comm _ _)
  rw [collapse_polar, collapse_polar, hz, hw, key _ hza, key _ hwa]

lemma surjOn_collapse : SurjOn (collapse a b) (closedBall 0 1) (closedBall 0 1) := by
  intro u hu
  rw [mem_closedBall_zero_iff] at hu
  rcases eq_or_ne u 0 with rfl | hu0
  · exact ⟨0, by simp, by simp [collapse]⟩
  set r := ‖u‖
  have e0 : angle a b r (-π) = -π := by simp [angle, press_neg_pi ha]
  have e1 : angle a b r π = π := by simp [angle, press_pi ha hab hb]
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc (by linarith [Real.pi_pos] : -π ≤ π)
    (continuous_angle (a := a) (b := b) r).continuousOn
    (show arg u ∈ Icc (angle a b r (-π)) (angle a b r π) by
      rw [e0, e1]; exact ⟨(neg_pi_lt_arg u).le, arg_le_pi u⟩)
  have hθ' : θ ∈ Ioc (-π) π := ⟨hθ.1.lt_of_ne fun e => by
    rw [← e, e0] at he
    linarith [neg_pi_lt_arg u], hθ.2⟩
  set z : ℂ := r * (cos θ + sin θ * I)
  have hr : ‖z‖ = r := by
    rw [norm_mul, norm_real, norm_cos_add_sin_mul_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg u)]
  have harg : arg z = θ := arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hu0) hθ'
  refine ⟨z, by rw [mem_closedBall_zero_iff, hr]; exact hu, ?_⟩
  rw [collapse_polar, hr, harg, he]
  exact norm_mul_cos_add_sin_mul_I u

end ArcCollapse

/-- A continuous surjection of the closed disc onto itself keeps the circle and collapses a given
closed connected proper part of it to one point, and nothing else. -/
theorem exists_collapse_arc {K : Set ℂ} (hK : K ⊆ sphere 0 1) (hKc : IsCompact K)
    (hKconn : IsPreconnected K) (hne : K.Nonempty) (hproper : ∃ z ∈ sphere (0 : ℂ) 1, z ∉ K) :
    ∃ c : ℂ → ℂ, Continuous c ∧ (∀ z, ‖c z‖ = ‖z‖) ∧
      SurjOn c (closedBall 0 1) (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1,
        c z = c w ↔ z = w ∨ (z ∈ K ∧ w ∈ K) := by
  obtain ⟨z₀, hz₀, hz₀K⟩ := hproper
  rw [mem_sphere_zero_iff_norm] at hz₀
  have hz₀0 : z₀ ≠ 0 := fun e => by simp [e] at hz₀
  -- turn the point off the arc to `-1`
  set ρ : ℂ → ℂ := fun z => -(z / z₀)
  have hρn : ∀ z, ‖ρ z‖ = ‖z‖ := fun z => by simp [ρ, hz₀]
  have hρc : Continuous ρ := by fun_prop
  have hρi : Function.Injective ρ := fun z w h => by
    simpa [ρ, div_left_inj' hz₀0] using h
  have hslit : ρ '' K ⊆ slitPlane := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_slitPlane_iff_arg]
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 (hK hz)
    refine ⟨fun h => hz₀K ?_, fun h => by simpa [hρn, hn] using congrArg norm h⟩
    have hz' : ρ z = -1 := by
      rw [← norm_mul_exp_arg_mul_I (ρ z), hρn, hn, h]
      simp
    have : z / z₀ = 1 := by simpa [ρ] using hz'
    exact ((div_eq_one_iff_eq hz₀0).1 this) ▸ hz
  have hcont : ContinuousOn arg (ρ '' K) := fun z hz =>
    (continuousAt_arg (hslit hz)).continuousWithinAt
  set a := sInf (arg '' (ρ '' K))
  set b := sSup (arg '' (ρ '' K))
  have hcomp := (hKc.image hρc).image_of_continuousOn hcont
  have hne' : (arg '' (ρ '' K)).Nonempty := (hne.image ρ).image arg
  have hI : arg '' (ρ '' K) = Icc a b :=
    eq_Icc_csInf_csSup_of_connected_bdd_closed
      ⟨hne', (hKconn.image ρ hρc.continuousOn).image arg hcont⟩
      hcomp.bddBelow hcomp.bddAbove hcomp.isClosed
  have hab : a ≤ b := csInf_le_csSup hne' hcomp.bddBelow hcomp.bddAbove
  obtain ⟨_, ⟨za, -, rfl⟩, hza⟩ := hcomp.sInf_mem hne'
  obtain ⟨_, ⟨zb, hzb', rfl⟩, hzb⟩ := hcomp.sSup_mem hne'
  have ha : -π < a := (neg_pi_lt_arg (ρ za)).trans_eq hza
  have hb : b < π := lt_of_eq_of_lt hzb.symm ((arg_le_pi _).lt_of_ne
    (mem_slitPlane_iff_arg.1 (hslit ⟨zb, hzb', rfl⟩)).1)
  have hmem : ∀ z, z ∈ K ↔ ‖z‖ = 1 ∧ arg (ρ z) ∈ Icc a b := fun z => by
    refine ⟨fun h => ⟨mem_sphere_zero_iff_norm.1 (hK h), hI ▸ ⟨_, ⟨z, h, rfl⟩, rfl⟩⟩, fun h => ?_⟩
    obtain ⟨_, ⟨w, hw, rfl⟩, hwz⟩ := hI.symm ▸ h.2
    have : ρ w = ρ z := ext_norm_arg
      (by rw [hρn, hρn, h.1, mem_sphere_zero_iff_norm.1 (hK hw)]) hwz
    exact hρi this ▸ hw
  refine ⟨fun z => ArcCollapse.collapse a b (ρ z),
    (ArcCollapse.continuous_collapse ha hab hb).comp hρc,
    fun z => by rw [ArcCollapse.norm_collapse, hρn], fun u hu => ?_, fun z hz w hw => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := ArcCollapse.surjOn_collapse ha hab hb hu
    rw [mem_closedBall_zero_iff] at hv
    refine ⟨-(v * z₀), by simpa [hz₀] using hv, ?_⟩
    show ArcCollapse.collapse a b (-(-(v * z₀) / z₀)) = _
    rw [neg_div, neg_neg, mul_div_cancel_right₀ v hz₀0]
  · rw [mem_closedBall_zero_iff, ← hρn] at hz hw
    refine ⟨fun h => ?_, ?_⟩
    · rcases ArcCollapse.collapse_eq ha hab hb hz hw h with e | ⟨h1, h2, h3, h4⟩
      · exact .inl (hρi e)
      · exact .inr ⟨(hmem z).2 ⟨hρn z ▸ h1, h3⟩, (hmem w).2 ⟨hρn w ▸ h2, h4⟩⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · rfl
      · exact ArcCollapse.collapse_arc hab ((hρn z).trans ((hmem z).1 h1).1)
          ((hρn w).trans ((hmem w).1 h2).1) ((hmem z).1 h1).2 ((hmem w).1 h2).2

end Canon

end
