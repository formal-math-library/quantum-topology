import Canon.Topology.Plane.JordanSchoenflies.Defs
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
open Set Topology Metric

namespace Schoenflies

namespace Log

open Complex
open scoped Real

/-- A continuous nowhere-zero map on `ℂ` has a continuous logarithm. -/
theorem exists_log (F : ℂ → ℂ) (hF : Continuous F) (h0 : ∀ w, F w ≠ 0) :
    ∃ G : ℂ → ℂ, Continuous G ∧ ∀ w, exp (G w) = F w := by
  let H : C(unitInterval × ℂ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨F ((p.1 : ℂ) * p.2), h0 _⟩, (hF.comp (by fun_prop)).subtype_mk _⟩
  let f : C(ℂ, ℂ) := ContinuousMap.const ℂ (log (F 0))
  have H_0 : ∀ a, H (0, a) = (⟨exp (f a), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := by
    intro a; apply Subtype.ext; simp [H, f, exp_log (h0 0)]
  let L := isCoveringMap_exp.liftHomotopy H f H_0
  refine ⟨fun w => L (1, w), by fun_prop, fun w => ?_⟩
  have := congrFun (isCoveringMap_exp.liftHomotopy_lifts H f H_0) (1, w)
  simpa [H, L] using congrArg Subtype.val this

/-- A continuous map `ℝ → ℂ` with values in `2πiℤ` is constant. -/
theorem const_of_exp_eq_one (φ : ℝ → ℂ) (hφ : Continuous φ) (h1 : ∀ x, exp (φ x) = 1)
    (a b : ℝ) : φ a = φ b := by
  have key : ∀ x, ∃ n : ℤ, φ x = n * (2 * π * I) := fun x => exp_eq_one_iff.1 (h1 x)
  obtain ⟨m, hm⟩ := key a
  obtain ⟨n, hn⟩ := key b
  have him : ∀ x, ∃ k : ℤ, (φ x).im = 2 * π * k := fun x => by
    obtain ⟨k, hk⟩ := key x; exact ⟨k, by rw [hk]; simp <;> ring⟩
  have hc : ContinuousOn (fun x => (φ x).im) (uIcc a b) := by fun_prop
  have ivt := intermediate_value_uIcc hc
  rcases lt_trichotomy m n with h | h | h
  · have : 2 * π * m + π ∈ uIcc (φ a).im (φ b).im := by
      obtain ⟨ma, ha⟩ := him a
      obtain ⟨nb, hb⟩ := him b
      have hma : ma = m := by
        have : (φ a).im = 2 * π * m := by rw [hm]; simp <;> ring
        have h2 : (2 * π) * (ma : ℝ) = (2 * π) * m := by linarith
        exact_mod_cast mul_left_cancel₀ (by positivity) h2
      have hnb : nb = n := by
        have : (φ b).im = 2 * π * n := by rw [hn]; simp <;> ring
        have h2 : (2 * π) * (nb : ℝ) = (2 * π) * n := by linarith
        exact_mod_cast mul_left_cancel₀ (by positivity) h2
      rw [ha, hb, hma, hnb]
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      apply Set.mem_uIcc_of_le <;> nlinarith [Real.pi_pos]
    obtain ⟨x, -, hx⟩ := ivt this
    obtain ⟨k, hk⟩ := him x
    have : (2 * k - 2 * m - 1 : ℝ) * π = 0 := by simp at hx; linarith
    have : (2 * k - 2 * m - 1 : ℝ) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h Real.pi_ne_zero
    have : (2 * k - 2 * m - 1 : ℤ) = 0 := by exact_mod_cast this
    omega
  · rw [hm, hn, h]
  · have : 2 * π * m - π ∈ uIcc (φ a).im (φ b).im := by
      obtain ⟨ma, ha⟩ := him a
      obtain ⟨nb, hb⟩ := him b
      have hma : ma = m := by
        have : (φ a).im = 2 * π * m := by rw [hm]; simp <;> ring
        have h2 : (2 * π) * (ma : ℝ) = (2 * π) * m := by linarith
        exact_mod_cast mul_left_cancel₀ (by positivity) h2
      have hnb : nb = n := by
        have : (φ b).im = 2 * π * n := by rw [hn]; simp <;> ring
        have h2 : (2 * π) * (nb : ℝ) = (2 * π) * n := by linarith
        exact_mod_cast mul_left_cancel₀ (by positivity) h2
      rw [ha, hb, hma, hnb]
      have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      apply Set.mem_uIcc_of_ge <;> nlinarith [Real.pi_pos]
    obtain ⟨x, -, hx⟩ := ivt this
    obtain ⟨k, hk⟩ := him x
    have : (2 * k - 2 * m + 1 : ℝ) * π = 0 := by simp at hx; linarith
    have : (2 * k - 2 * m + 1 : ℝ) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h Real.pi_ne_zero
    have : (2 * k - 2 * m + 1 : ℤ) = 0 := by exact_mod_cast this
    omega

/-- The identity of a circle has no continuous logarithm along the angle. -/
theorem circle (ψ : ℝ → ℂ) (hψ : Continuous ψ) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ θ : ℝ, exp (ψ θ) = c * exp (θ * I)) (hper : ψ 0 = ψ (2 * π)) : False := by
  have := const_of_exp_eq_one (fun θ : ℝ => ψ θ - θ * I - log c) (by fun_prop)
    (fun θ => by
      rw [exp_sub, exp_sub, h, exp_log hc]
      field_simp [exp_ne_zero _]) 0 (2 * π)
  simp only [ofReal_zero, zero_mul, sub_zero, hper] at this
  apply two_pi_I_ne_zero
  push_cast at this
  linear_combination this

/-- Logarithm by a slit-plane factor. -/
def Lf (u c : ℂ) (d : ℂ) : ℂ := log (u * d) + c

theorem rot (u c d : ℂ) (ci : ℝ) (hci : c.im = ci) (hu : exp c * u = 1) (hd : d ≠ 0)
    (hre : 0 ≤ (u * d).re) : ContinuousAt (Lf u c) d ∧ exp (Lf u c d) = d ∧
      ci - π / 2 ≤ (Lf u c d).im ∧ (Lf u c d).im ≤ ci + π / 2 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hud : u * d ≠ 0 := mul_ne_zero hu0 hd
  have hs : u * d ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases hre.lt_or_eq with h | h
    · exact Or.inl h
    · right; intro him; apply hud
      exact Complex.ext (by rw [zero_re]; exact h.symm) (by rw [zero_im]; exact him)
  have harg := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((continuousAt_clog hs).comp (continuousAt_const.mul continuousAt_id)).add
      continuousAt_const
  · simp only [Lf]; rw [exp_add, exp_log hud]; linear_combination d * hu
  · simp only [Lf, add_im, log_im, hci]; linarith [harg.1]
  · simp only [Lf, add_im, log_im, hci]; linarith [harg.2]

theorem corner (L L' : ℂ) (n : ℤ) (h : exp L = exp L') (h1 : 2 * π * n - 2 * π < L.im - L'.im)
    (h2 : L.im - L'.im < 2 * π * n + 2 * π) : L = L' + n * (2 * π * I) := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  have him : L.im - L'.im = 2 * π * m := by rw [hm]; simp <;> ring
  have hp := Real.pi_pos
  have h3 : ((n : ℝ) - 1) * (2 * π) < m * (2 * π) := by nlinarith
  have h4 : (m : ℝ) * (2 * π) < ((n : ℝ) + 1) * (2 * π) := by nlinarith
  have h3' := lt_of_mul_lt_mul_right h3 (by positivity)
  have h4' := lt_of_mul_lt_mul_right h4 (by positivity)
  have e3 : n - 1 < m := by exact_mod_cast h3'
  have e4 : m < n + 1 := by exact_mod_cast h4'
  have : m = n := by omega
  rw [hm, this]

theorem side (G D : ℂ → ℂ) (hG : Continuous G) (hD : Continuous D) (hGe : ∀ w, exp (G w) = D w)
    (p : ℝ → ℂ) (hp : Continuous p) (L : ℂ → ℂ) (hL : ∀ x, ContinuousAt L (D (p x)))
    (hLe : ∀ x, exp (L (D (p x))) = D (p x)) :
    G (p 0) - L (D (p 0)) = G (p 1) - L (D (p 1)) := by
  refine const_of_exp_eq_one (fun x => G (p x) - L (D (p x))) ?_ (fun x => ?_) 0 1
  · exact (hG.comp hp).sub (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (f := fun y => D (p y)) (hL x) (hD.comp hp).continuousAt)
  · show exp (G (p x) - L (D (p x))) = 1
    rw [exp_sub, hGe, hLe x, div_self (by rw [← hLe x]; exact exp_ne_zero _)]

theorem transfer (K : Set ℂ) (z₁ z₂ : ℂ) (hd : ∀ w ∈ K, dist z₂ z₁ < dist w z₁)
    (h : ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ w ∈ K, exp (g w) = w - z₁) :
    ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ w ∈ K, exp (g w) = w - z₂ := by
  obtain ⟨g, hg, hge⟩ := h
  have hne : ∀ w ∈ K, w - z₁ ≠ 0 := fun w hw h0 => by
    have := hd w hw; rw [dist_eq_norm w, h0, norm_zero] at this
    exact absurd this (not_lt.2 dist_nonneg)
  have hre : ∀ w ∈ K, 0 < ((w - z₂) / (w - z₁)).re := by
    intro w hw
    have ht : ‖(z₂ - z₁) / (w - z₁)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hne w hw)), ← dist_eq_norm, ← dist_eq_norm]
      exact hd w hw
    have hq : (w - z₂) / (w - z₁) = 1 - (z₂ - z₁) / (w - z₁) := by
      field_simp [hne w hw] <;> ring
    rw [hq, sub_re, one_re]
    linarith [re_le_norm ((z₂ - z₁) / (w - z₁))]
  refine ⟨fun w => g w + log ((w - z₂) / (w - z₁)), ?_, fun w hw => ?_⟩
  · refine hg.add fun w hw => ?_
    exact (ContinuousAt.comp (f := fun w => (w - z₂) / (w - z₁))
      (continuousAt_clog (Or.inl (hre w hw)))
      ((continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
        (hne w hw))).continuousWithinAt
  · have hq : (w - z₂) / (w - z₁) ≠ 0 := fun h0 => by
      have := hre w hw; rw [h0, zero_re] at this; exact lt_irrefl _ this
    show exp (g w + log ((w - z₂) / (w - z₁))) = w - z₂
    rw [exp_add, hge w hw, exp_log hq]
    field_simp [hne w hw]

theorem far (K : Set ℂ) (hK : IsCompact K) : ∃ M : ℝ, ∀ z', M < ‖z'‖ →
    ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ w ∈ K, exp (g w) = w - z' := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine ⟨max M 0, fun z' hz' => ?_⟩
  have hz'' : 0 < ‖z'‖ := lt_of_le_of_lt (le_max_right M 0) hz'
  have hz0 : z' ≠ 0 := norm_pos_iff.1 hz''
  have hre : ∀ w ∈ K, 0 < (1 - w / z').re := by
    intro w hw
    have : ‖w / z'‖ < 1 := by
      rw [norm_div, div_lt_one hz'']
      exact lt_of_le_of_lt (hM w hw) (lt_of_le_of_lt (le_max_left M 0) hz')
    rw [sub_re, one_re]; linarith [re_le_norm (w / z')]
  refine ⟨fun w => log (-z') + log (1 - w / z'), ?_, fun w hw => ?_⟩
  · refine continuousOn_const.add fun w hw => ?_
    exact (ContinuousAt.comp (f := fun w => 1 - w / z') (continuousAt_clog (Or.inl (hre w hw)))
      (continuousAt_const.sub (continuousAt_id.div_const z'))).continuousWithinAt
  · have hq : 1 - w / z' ≠ 0 := fun h0 => by
      have := hre w hw; rw [h0, zero_re] at this; exact lt_irrefl _ this
    show exp (log (-z') + log (1 - w / z')) = w - z'
    rw [exp_add, exp_log (neg_ne_zero.2 hz0), exp_log hq]
    field_simp <;> ring

theorem log_of_unbounded (K : Set ℂ) (z : ℂ) (hK : IsCompact K) (hz : z ∉ K)
    (hub : ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z)) :
    ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ w ∈ K, exp (g w) = w - z := by
  let Q : ℂ → Prop := fun z' => ∃ g : ℂ → ℂ, ContinuousOn g K ∧ ∀ w ∈ K, exp (g w) = w - z'
  have loc : ∀ z' ∉ K, ∃ ε > 0, ∀ y ∈ ball z' ε, y ∉ K ∧ (Q z' → Q y) ∧ (Q y → Q z') := by
    intro z' hz'
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z' hz'
    refine ⟨ε / 2, by positivity, fun y hy => ⟨?_, ?_, ?_⟩⟩
    · exact hball (ball_subset_ball (by linarith) hy)
    · refine transfer K z' y fun w hw => ?_
      have h1 : ε ≤ dist w z' := not_lt.1 fun h => hball h hw
      rw [mem_ball] at hy; linarith
    · refine transfer K y z' fun w hw => ?_
      have h1 : ε ≤ dist w z' := not_lt.1 fun h => hball h hw
      rw [mem_ball] at hy
      have := dist_triangle w y z'
      rw [dist_comm]; linarith
  have hO1 : IsOpen {y | y ∉ K ∧ Q y} := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyK, hQ⟩
    obtain ⟨ε, hε, hl⟩ := loc y hyK
    exact ⟨ε, hε, fun x hx => ⟨(hl x hx).1, (hl x hx).2.1 hQ⟩⟩
  have hO2 : IsOpen {y | y ∉ K ∧ ¬ Q y} := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyK, hQ⟩
    obtain ⟨ε, hε, hl⟩ := loc y hyK
    exact ⟨ε, hε, fun x hx => ⟨(hl x hx).1, fun h => hQ ((hl x hx).2.2 h)⟩⟩
  have hsub : connectedComponentIn Kᶜ z ⊆ {y | y ∉ K ∧ Q y} ∪ {y | y ∉ K ∧ ¬ Q y} := by
    intro y hy
    have hyK : y ∉ K := connectedComponentIn_subset _ _ hy
    by_cases hQ : Q y
    · exact Or.inl ⟨hyK, hQ⟩
    · exact Or.inr ⟨hyK, hQ⟩
  have hdisj : Disjoint {y | y ∉ K ∧ Q y} {y | y ∉ K ∧ ¬ Q y} :=
    Set.disjoint_left.2 fun y h1 h2 => h2.2 h1.2
  rcases isPreconnected_connectedComponentIn.subset_or_subset hO1 hO2 hdisj hsub with h | h
  · exact (h (mem_connectedComponentIn hz)).2
  · exfalso
    obtain ⟨M, hM⟩ := far K hK
    apply hub
    refine isBounded_iff_forall_norm_le.2 ⟨M, fun y hy => ?_⟩
    by_contra hlt
    exact (h hy).2 (hM y (not_le.1 hlt))

theorem no_log_of_bounded (K : Set ℂ) (z : ℂ) (hK : IsCompact K) (hz : z ∉ K)
    (hb : Bornology.IsBounded (connectedComponentIn Kᶜ z)) (g : ℂ → ℂ) (hg : ContinuousOn g K)
    (hge : ∀ w ∈ K, exp (g w) = w - z) : False := by
  set U := connectedComponentIn Kᶜ z with hU
  have hUo : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hfr : frontier U ⊆ K := by
    intro x hx
    by_contra hxK
    have hxU : x ∈ U := by
      have hV : IsOpen (connectedComponentIn Kᶜ x) :=
        hK.isClosed.isOpen_compl.connectedComponentIn
      have hxV : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
      obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 (frontier_subset_closure hx) _ hV hxV
      rw [connectedComponentIn_eq hyV, ← connectedComponentIn_eq hyU] at hxV
      exact hxV
    exact hx.2 (by rw [hUo.interior_eq]; exact hxU)
  obtain ⟨g', hg'⟩ : ∃ g' : C(ℂ, ℂ), ∀ w ∈ K, g' w = g w := by
    obtain ⟨g', hg'⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
      ⟨K.restrict g, hg.restrict⟩
    refine ⟨g', fun w hw => ?_⟩
    have := congrArg (fun f : C(K, ℂ) => f ⟨w, hw⟩) hg'
    exact this
  classical
  let F : ℂ → ℂ := fun w => if w ∈ U then exp (g' w) else w - z
  have hFc : Continuous F := by
    apply Continuous.if
    · intro a ha
      have haK : a ∈ K := hfr ha
      rw [hg' a haK, hge a haK]
    · exact continuous_exp.comp g'.continuous
    · exact continuous_id.sub continuous_const
  have hF0 : ∀ w, F w ≠ 0 := by
    intro w; simp only [F]; split_ifs with hw
    · exact exp_ne_zero _
    · exact sub_ne_zero.2 fun h => hw (by rw [h]; exact hzU)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
  set r : ℝ := max C 0 + ‖z‖ + 1 with hr
  have hr0 : 0 < r := by positivity
  have hout : ∀ θ : ℝ, F (z + r * exp (θ * I)) = r * exp (θ * I) := by
    intro θ
    have hn : ‖(r : ℂ) * exp (θ * I)‖ = r := by
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
    have hnot : z + r * exp (θ * I) ∉ U := by
      intro hin
      have h1 := hC _ hin
      have h2 := norm_sub_norm_le ((r : ℂ) * exp (θ * I)) (-z)
      rw [sub_neg_eq_add, norm_neg, hn, add_comm] at h2
      linarith [le_max_left C 0]
    simp only [F, if_neg hnot, add_sub_cancel_left]
  obtain ⟨G, hG, hGe⟩ := exists_log F hFc hF0
  refine circle (fun θ : ℝ => G (z + r * exp (θ * I))) (by fun_prop) r
    (by exact_mod_cast hr0.ne') (fun θ => by beta_reduce; rw [hGe, hout]) ?_
  beta_reduce
  rw [show ((2 * π : ℝ) : ℂ) * I = 2 * π * I by push_cast; ring, exp_two_pi_mul_I, ofReal_zero,
    zero_mul, exp_zero]

end Log

open scoped Real in
open Log Complex in
theorem logCrit : LogCrit := by
  intro K z hK hz
  constructor
  · intro hins
    exact log_of_unbounded K z hK hz fun hb => hins ⟨hz, hb⟩
  · rintro ⟨g, hg, hge⟩ ⟨-, hb⟩
    exact no_log_of_bounded K z hK hz hb g hg hge

open scoped Real in
open Log Complex in
theorem crossing : Crossing := by
  intro a b c d h v hh hv hbox h0 h1 v0 v1
  by_contra hne
  push Not at hne
  let P := projIcc (0 : ℝ) 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  have P0 : P 0 = 0 := Subtype.ext (by simp [P])
  have P1 : P 1 = 1 := Subtype.ext (by simp [P])
  let D : ℂ → ℂ := fun w => h (P w.re) - v (P w.im)
  have hD : Continuous D :=
    (hh.comp (hP.comp continuous_re)).sub (hv.comp (hP.comp continuous_im))
  have hD0 : ∀ w, D w ≠ 0 := fun w => sub_ne_zero.2 (hne _ _)
  obtain ⟨G, hG, hGe⟩ := exists_log D hD hD0
  have s0 : ∀ w : ℂ, w.im = 0 → 0 ≤ ((-I) * D w).re := by
    intro w hw; simp only [D, hw, P0]; simp
    linarith [(hbox (P w.re)).2.1.1]
  have s1' : ∀ w : ℂ, w.re = 1 → 0 ≤ ((1 : ℂ) * D w).re := by
    intro w hw; simp only [D, hw, P1]; simp
    linarith [(hbox (P w.im)).2.2.1.2]
  have s2 : ∀ w : ℂ, w.im = 1 → 0 ≤ (I * D w).re := by
    intro w hw; simp only [D, hw, P1]; simp
    linarith [(hbox (P w.re)).2.1.2]
  have s3 : ∀ w : ℂ, w.re = 0 → 0 ≤ ((-1) * D w).re := by
    intro w hw; simp only [D, hw, P0]; simp
    linarith [(hbox (P w.im)).2.2.1.1]
  have hI2 : exp (π / 2 * I) = I := by
    rw [exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp
  have u0 : exp (π / 2 * I) * (-I) = 1 := by rw [hI2]; simp
  have u1 : exp 0 * 1 = 1 := by simp
  have u2 : exp (-(π / 2 * I)) * I = 1 := by rw [exp_neg, hI2]; simp
  have u3 : exp (π * I) * (-1) = 1 := by rw [exp_pi_mul_I]; simp
  have c0 : (π / 2 * I : ℂ).im = π / 2 := by simp
  have c1 : (0 : ℂ).im = 0 := rfl
  have c2 : (-(π / 2 * I) : ℂ).im = -(π / 2) := by simp
  have c3 : (π * I : ℂ).im = π := by simp
  have r0 := fun w hw => rot _ _ _ _ c0 u0 (hD0 w) (s0 w hw)
  have r1 := fun w hw => rot _ _ _ _ c1 u1 (hD0 w) (s1' w hw)
  have r2 := fun w hw => rot _ _ _ _ c2 u2 (hD0 w) (s2 w hw)
  have r3 := fun w hw => rot _ _ _ _ c3 u3 (hD0 w) (s3 w hw)
  have e0 := side G D hG hD hGe (fun x : ℝ => (x : ℂ)) (by fun_prop) (Lf (-I) (π / 2 * I))
    (fun x => (r0 _ (by simp)).1) (fun x => (r0 _ (by simp)).2.1)
  have e1 := side G D hG hD hGe (fun y : ℝ => 1 + y * I) (by fun_prop) (Lf 1 0)
    (fun x => (r1 _ (by simp)).1) (fun x => (r1 _ (by simp)).2.1)
  have e2 := side G D hG hD hGe (fun x : ℝ => x + I) (by fun_prop) (Lf I (-(π / 2 * I)))
    (fun x => (r2 _ (by simp)).1) (fun x => (r2 _ (by simp)).2.1)
  have e3 := side G D hG hD hGe (fun y : ℝ => y * I) (by fun_prop) (Lf (-1) (π * I))
    (fun x => (r3 _ (by simp)).1) (fun x => (r3 _ (by simp)).2.1)
  simp only [ofReal_zero, ofReal_one, zero_mul, one_mul, add_zero, zero_add] at e0 e1 e2 e3
  have hp := Real.pi_pos
  let L0 := Lf (-I) (π / 2 * I)
  let L1 := Lf 1 0
  let L2 := Lf I (-(π / 2 * I))
  let L3 := Lf (-1) (π * I)
  have k0 := corner (L3 (D 0)) (L0 (D 0)) 0 (by rw [(r3 0 (by simp)).2.1, (r0 0 (by simp)).2.1])
    (by push_cast; linarith [(r3 0 (by simp)).2.2.1, (r0 0 (by simp)).2.2.2])
    (by push_cast; linarith [(r3 0 (by simp)).2.2.2, (r0 0 (by simp)).2.2.1])
  have k1 := corner (L0 (D 1)) (L1 (D 1)) 0 (by rw [(r0 1 (by simp)).2.1, (r1 1 (by simp)).2.1])
    (by push_cast; linarith [(r0 1 (by simp)).2.2.1, (r1 1 (by simp)).2.2.2])
    (by push_cast; linarith [(r0 1 (by simp)).2.2.2, (r1 1 (by simp)).2.2.1])
  have k2 := corner (L1 (D (1 + I))) (L2 (D (1 + I))) 0
    (by rw [(r1 (1 + I) (by simp)).2.1, (r2 (1 + I) (by simp)).2.1])
    (by push_cast; linarith [(r1 (1 + I) (by simp)).2.2.1, (r2 (1 + I) (by simp)).2.2.2])
    (by push_cast; linarith [(r1 (1 + I) (by simp)).2.2.2, (r2 (1 + I) (by simp)).2.2.1])
  have k3 := corner (L3 (D I)) (L2 (D I)) 1 (by rw [(r3 I (by simp)).2.1, (r2 I (by simp)).2.1])
    (by push_cast; linarith [(r3 I (by simp)).2.2.1, (r2 I (by simp)).2.2.2])
    (by push_cast; linarith [(r3 I (by simp)).2.2.2, (r2 I (by simp)).2.2.1])
  simp only [Int.cast_zero, Int.cast_one, zero_mul, add_zero, one_mul] at k0 k1 k2 k3
  apply two_pi_I_ne_zero
  linear_combination -(e0 + e1 - e2 - e3 - k0 - k1 - k2 + k3)

end Schoenflies
