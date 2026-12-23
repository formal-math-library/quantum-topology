import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Interpolation
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.TrimmedChart
import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy

/-!
# A parameter that passes two windows as the figure eight does

Two lines on a closed curve that do not meet are followed, in a suitable parameter of the curve,
near the times `0` and `1/2` as the two branches of the figure eight follow their axes.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace Canon.Skein.DiscPlumbing

open Plumbing Closure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Two functions with positive derivative that agree near a point join to one. -/
lemma contDiff_join {c : ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ∀ x, 0 < deriv f x) (hg' : ∀ x, 0 < deriv g x) (he : f =ᶠ[𝓝 c] g) :
    ContDiff ℝ ∞ (fun x => if x ≤ c then f x else g x) ∧
      ∀ x, 0 < deriv (fun x => if x ≤ c then f x else g x) x := by
  have key : ∀ x, (fun x => if x ≤ c then f x else g x) =ᶠ[𝓝 x] f ∨
      (fun x => if x ≤ c then f x else g x) =ᶠ[𝓝 x] g := fun x => by
    rcases lt_trichotomy x c with h | rfl | h
    · left
      filter_upwards [eventually_lt_nhds h] with y hy using if_pos hy.le
    · left
      filter_upwards [he] with y hy
      split_ifs
      · rfl
      · exact hy.symm
    · right
      filter_upwards [eventually_gt_nhds h] with y hy using if_neg (not_le.2 hy)
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_⟩ <;> rcases key x with h | h
  · exact hf.contDiffAt.congr_of_eventuallyEq h
  · exact hg.contDiffAt.congr_of_eventuallyEq h
  · rw [h.deriv_eq]; exact hf' x
  · rw [h.deriv_eq]; exact hg' x

/-- An increasing function that is the coordinate `wcoord` on `[-3/32, 3/32]`. -/
def windowCoord (t : ℝ) : ℝ := wcoord (trim (8 * t) / 8)

lemma windowCoord_eq {t : ℝ} (ht : |t| ≤ 3 / 32) : windowCoord t = wcoord t := by
  rw [windowCoord, trim_eq_self (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith),
    mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)]

lemma contDiff_windowCoord : ContDiff ℝ ∞ windowCoord :=
  contDiff_wcoord.comp ((contDiff_trim.comp (contDiff_const.mul contDiff_id)).div_const _)

lemma deriv_windowCoord_pos (t : ℝ) : 0 < deriv windowCoord t := by
  set m := trim (8 * t) / 8 with hm
  have hin : HasDerivAt (fun s => trim (8 * s) / 8) (deriv trim (8 * t)) t := by
    have h := ((contDiff_trim.differentiable (by simp) (8 * t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul 8)).div_const 8
    simpa using h
  have hw : HasDerivAt wcoord
      (8 * (2 * π * cn m) * cn m + 8 * sn m * -(2 * π * sn m)) m :=
    ((hasDerivAt_sn m).const_mul 8).mul (hasDerivAt_cn m)
  have h : HasDerivAt windowCoord _ t := hw.comp t hin
  rw [h.deriv]
  refine mul_pos ?_ (deriv_trim_pos _)
  have habs : |m| < 1 / 8 := by
    rw [hm, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [abs_trim_lt (8 * t)]
  have hc : 0 < cn (2 * m) := by
    refine Real.cos_pos_of_mem_Ioo ?_
    have := abs_lt.1 habs
    constructor <;> nlinarith [Real.pi_pos]
  have hd : cn (2 * m) = cn m ^ 2 - sn m ^ 2 := by
    simp only [cn, sn]
    rw [show 2 * π * (2 * m) = 2 * (2 * π * m) by ring, Real.cos_two_mul']
  nlinarith [Real.pi_pos]

lemma wcoord_add_half (t : ℝ) : wcoord (t + 1 / 2) = wcoord t := by
  simp only [wcoord, sn, cn, show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, Real.sin_add_pi,
    Real.cos_add_pi]
  ring

lemma wcoord_add_int (t : ℝ) (k : ℤ) : wcoord (t + k) = wcoord t := by
  have h : Periodic wcoord 1 := fun t => by simp [wcoord, sn_add_one, cn_add_one]
  simpa using h.int_mul k t

/-- Two increasing functions with values alternating modulo one are followed by one change of
parameter near the times `0` and `1/2`. -/
theorem exists_window_parameter {F G : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hF' : ∀ x, 0 < deriv F x) (hG' : ∀ x, 0 < deriv G x)
    (hFG : ∀ x y, F x < G y ∧ G y < F x + 1) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ t, 0 < deriv σ t) ∧ (∀ t, σ (t + 1) = σ t + 1) ∧
      (∀ t, |t| ≤ 3 / 32 → σ t = F (wcoord t)) ∧
      ∀ t, |t - 1 / 2| ≤ 3 / 32 → σ t = G (wcoord t) := by
  set f0 := fun t => F (windowCoord t)
  set g1 := fun t => G (windowCoord (t - 1 / 2))
  set f1 := fun t => F (windowCoord (t - 1)) + 1
  have hf0 : ContDiff ℝ ∞ f0 := hF.comp contDiff_windowCoord
  have hg1 : ContDiff ℝ ∞ g1 :=
    hG.comp (contDiff_windowCoord.comp (contDiff_id.sub contDiff_const))
  have hf1 : ContDiff ℝ ∞ f1 :=
    (hF.comp (contDiff_windowCoord.comp (contDiff_id.sub contDiff_const))).add contDiff_const
  have hchain : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ x, 0 < deriv f x) → ∀ c t,
      HasDerivAt (fun t => f (windowCoord (t - c)))
        (deriv f (windowCoord (t - c)) * deriv windowCoord (t - c)) t := fun {f} hf _ c t => by
    have h := (hf.differentiable (by simp) (windowCoord (t - c))).hasDerivAt.comp t
      (((contDiff_windowCoord.differentiable (by simp) (t - c)).hasDerivAt).comp t
        ((hasDerivAt_id t).sub_const c))
    exact h.congr_deriv (by rw [mul_one])
  have hf0' : ∀ t, 0 < deriv f0 t := fun t => by
    have h := hchain hF hF' 0 t
    simp only [sub_zero] at h
    rw [h.deriv]
    exact mul_pos (hF' _) (deriv_windowCoord_pos _)
  have hg1' : ∀ t, 0 < deriv g1 t := fun t => by
    rw [(hchain hG hG' (1 / 2) t).deriv]
    exact mul_pos (hG' _) (deriv_windowCoord_pos _)
  have hf1' : ∀ t, 0 < deriv f1 t := fun t => by
    rw [((hchain hF hF' 1 t).add_const 1).deriv]
    exact mul_pos (hF' _) (deriv_windowCoord_pos _)
  obtain ⟨τ₁, hτ₁, hτ₁', e₁, he₁, h₁a, h₁b⟩ := exists_increasing_interpolation
    (show (3 / 32 : ℝ) < 13 / 32 by norm_num) hf0 hg1 hf0' hg1' (hFG _ _).1
  obtain ⟨τ₂, hτ₂, hτ₂', e₂, he₂, h₂a, h₂b⟩ := exists_increasing_interpolation
    (show (19 / 32 : ℝ) < 29 / 32 by norm_num) hg1 hf1 hg1' hf1' (hFG _ _).2
  have hnear : ∀ {e : ℝ} {f g : ℝ → ℝ} {c : ℝ}, 0 < e → (∀ x, |x - c| ≤ e → f x = g x) →
      f =ᶠ[𝓝 c] g := fun {e} {f g c} he h => by
    filter_upwards [Metric.ball_mem_nhds c he] with x hx
    exact h x (le_of_lt (by rwa [Metric.mem_ball, Real.dist_eq] at hx))
  set J₁ := fun x => if x ≤ 3 / 32 then f0 x else τ₁ x with hJ₁
  obtain ⟨hJ₁s, hJ₁'⟩ := contDiff_join hf0 hτ₁ hf0' hτ₁' (hnear he₁ h₁a).symm
  set J₂ := fun x => if x ≤ 13 / 32 then J₁ x else g1 x with hJ₂
  obtain ⟨hJ₂s, hJ₂'⟩ := contDiff_join hJ₁s hg1 hJ₁' hg1'
    (c := 13 / 32) (by
      filter_upwards [eventually_gt_nhds (show (3 / 32 : ℝ) < 13 / 32 by norm_num),
        hnear he₁ h₁b] with x hx hx'
      rwa [if_neg (not_le.2 hx)])
  set J₃ := fun x => if x ≤ 19 / 32 then J₂ x else τ₂ x with hJ₃
  obtain ⟨hJ₃s, hJ₃'⟩ := contDiff_join hJ₂s hτ₂ hJ₂' hτ₂'
    (c := 19 / 32) (by
      filter_upwards [eventually_gt_nhds (show (13 / 32 : ℝ) < 19 / 32 by norm_num),
        hnear he₂ h₂a] with x hx hx'
      rw [if_neg (not_le.2 hx), hx'])
  set S := fun x => if x ≤ 29 / 32 then J₃ x else f1 x with hS
  obtain ⟨hSs, hS'⟩ := contDiff_join hJ₃s hf1 hJ₃' hf1'
    (c := 29 / 32) (by
      filter_upwards [eventually_gt_nhds (show (19 / 32 : ℝ) < 29 / 32 by norm_num),
        hnear he₂ h₂b] with x hx hx'
      rwa [if_neg (not_le.2 hx)])
  have hS0 : ∀ x, x ≤ 3 / 32 → S x = f0 x := fun x hx => by
    simp only [hS, hJ₃, hJ₂, hJ₁]
    rw [if_pos (by linarith), if_pos (by linarith), if_pos (by linarith), if_pos hx]
  have hSh : ∀ x, |x - 1 / 2| ≤ 3 / 32 → S x = g1 x := fun x hx => by
    obtain ⟨a, b⟩ := abs_le.1 hx
    simp only [hS, hJ₃, hJ₂, hJ₁]
    rw [if_pos (by linarith), if_pos (by linarith)]
    split_ifs with c₁ c₂
    · linarith
    · exact h₁b x (by rw [show x = 13 / 32 by linarith, sub_self, abs_zero]; exact he₁.le)
    · rfl
  have hS1 : ∀ x, 29 / 32 ≤ x → S x = f1 x := fun x hx => by
    simp only [hS, hJ₃]
    split_ifs with c₁ c₂
    · linarith
    · exact h₂b x (by rw [show x = 29 / 32 by linarith, sub_self, abs_zero]; exact he₂.le)
    · rfl
  set σ := fun t : ℝ => S (Int.fract t) + ⌊t⌋ with hσ
  -- near every parameter `σ` is a shift of a smooth increasing function
  have hloc : ∀ t, ∃ g : ℝ → ℝ, ∃ k : ℝ, ContDiff ℝ ∞ g ∧ (∀ x, 0 < deriv g x) ∧
      σ =ᶠ[𝓝 t] fun u => g (u - k) + k := fun t => by
    rcases (Int.fract_nonneg t).lt_or_eq with h | h
    · refine ⟨S, ⌊t⌋, hSs, hS', ?_⟩
      have h1 : (⌊t⌋ : ℝ) < t := by linarith [Int.self_sub_floor t]
      filter_upwards [eventually_gt_nhds h1, eventually_lt_nhds (Int.lt_floor_add_one t)]
        with u hu hu'
      have e : ⌊u⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨hu.le, hu'⟩
      simp only [hσ, Int.fract, e]
    · refine ⟨f0, ⌊t⌋, hf0, hf0', ?_⟩
      have h1 : t = ⌊t⌋ := by linarith [Int.self_sub_floor t]
      filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 3 / 32 by norm_num)] with u hu
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
      rcases le_or_gt t u with hu' | hu'
      · have e : ⌊u⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
        simp only [hσ, Int.fract, e]
        rw [hS0 _ (by linarith)]
      · have e : ⌊u⌋ = ⌊t⌋ - 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        simp only [hσ, Int.fract, e]
        push_cast
        rw [hS1 _ (by linarith)]
        show F (windowCoord (u - (↑⌊t⌋ - 1) - 1)) + 1 + (↑⌊t⌋ - 1) =
          F (windowCoord (u - ↑⌊t⌋)) + ↑⌊t⌋
        rw [show u - ((⌊t⌋ : ℝ) - 1) - 1 = u - ⌊t⌋ by ring]
        ring
  refine ⟨σ, contDiff_iff_contDiffAt.2 fun t => ?_, fun t => ?_, fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · obtain ⟨g, k, hg, -, he⟩ := hloc t
    exact ((hg.comp (contDiff_id.sub contDiff_const)).add contDiff_const).contDiffAt
      |>.congr_of_eventuallyEq he
  · obtain ⟨g, k, hg, hg', he⟩ := hloc t
    have hd : HasDerivAt (fun u => g (u - k) + k) (deriv g (t - k) * 1) t :=
      ((hg.differentiable (by simp) (t - k)).hasDerivAt.comp t
        ((hasDerivAt_id t).sub_const k)).add_const k
    rw [he.deriv_eq, hd.deriv, mul_one]
    exact hg' _
  · simp only [hσ, Int.fract_add_one, Int.floor_add_one]
    push_cast
    ring
  · obtain ⟨a, b⟩ := abs_le.1 ht
    rw [← windowCoord_eq ht]
    rcases le_or_gt 0 t with h | h
    · have e : ⌊t⌋ = 0 := Int.floor_eq_iff.2 ⟨by simpa, by push_cast; linarith⟩
      simp only [hσ, Int.fract, e, Int.cast_zero, sub_zero, add_zero]
      exact hS0 t b
    · have e : ⌊t⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      simp only [hσ, Int.fract, e]
      push_cast
      rw [hS1 _ (by linarith), sub_neg_eq_add]
      show F (windowCoord (t + 1 - 1)) + 1 + -1 = _
      rw [add_sub_cancel_right]
      ring
  · obtain ⟨a, b⟩ := abs_le.1 ht
    have e : ⌊t⌋ = 0 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    simp only [hσ, Int.fract, e, Int.cast_zero, sub_zero, add_zero]
    rw [hSh t ht]
    show G (windowCoord (t - 1 / 2)) = _
    rw [windowCoord_eq ht, ← wcoord_add_half (t - 1 / 2), sub_add_cancel]

/-- Disjoint increasing lifts of two lines to the parameter of a closed curve may be chosen to
alternate modulo one. -/
lemma exists_shift_alternating {X : Type*} {c : ℝ → X} (hc : Periodic c 1) {F G : ℝ → ℝ}
    (hF : Continuous F)
    (hG : Continuous G) (hne : ∀ x y, c (F x) ≠ c (G y)) :
    ∃ k : ℤ, ∀ x y, F x < G y + k ∧ G y + k < F x + 1 := by
  set k : ℤ := -⌊G 0 - F 0⌋ with hk
  have hne' : ∀ (x y : ℝ) (j : ℤ), F x ≠ G y + j := fun x y j h => hne x y (by
    rw [h]; simpa using hc.int_mul j (G y))
  have h0 : F 0 < G 0 + k ∧ G 0 + k < F 0 + 1 := by
    have h1 := Int.fract_nonneg (G 0 - F 0)
    have h2 := Int.fract_lt_one (G 0 - F 0)
    simp only [Int.fract] at h1 h2
    rw [hk]
    push_cast
    refine ⟨lt_of_le_of_ne (by linarith) ?_, by linarith⟩
    have := hne' 0 0 k
    rw [hk] at this
    push_cast at this
    exact this
  refine ⟨k, fun x y => ⟨?_, ?_⟩⟩
  · by_contra h
    obtain ⟨⟨x', y'⟩, h'⟩ := intermediate_value_univ ((0 : ℝ), (0 : ℝ)) (x, y)
      (f := fun p : ℝ × ℝ => F p.1 - (G p.2 + k)) (by fun_prop)
      (show (0 : ℝ) ∈ Icc (F 0 - (G 0 + k)) (F x - (G y + k)) from
        ⟨by linarith [h0.1], by linarith⟩)
    exact hne' x' y' k (sub_eq_zero.1 h')
  · by_contra h
    obtain ⟨⟨x', y'⟩, h'⟩ := intermediate_value_univ ((0 : ℝ), (0 : ℝ)) (x, y)
      (f := fun p : ℝ × ℝ => G p.2 + k - (F p.1 + 1)) (by fun_prop)
      (show (0 : ℝ) ∈ Icc (G 0 + k - (F 0 + 1)) (G y + k - (F x + 1)) from
        ⟨by linarith [h0.2], by linarith⟩)
    refine hne' x' y' (k - 1) ?_
    push_cast
    linarith [sub_eq_zero.1 h']

/-- A closed framed curve carrying two disjoint increasing lines, reparametrised so that it runs
through them near the times `0` and `1/2` as the figure eight runs along its axes. -/
theorem exists_window_band {b : ℝ → TangentBundle I M}
    (hb : IsFramedLinkBand fun _ : Fin 1 => b) {F G : ℝ → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hF' : ∀ x, 0 < deriv F x)
    (hG' : ∀ x, 0 < deriv G x) (hne : ∀ x y, (b (F x)).proj ≠ (b (G y)).proj) :
    ∃ b' : ℝ → TangentBundle I M, IsFramedLinkBand (fun _ : Fin 1 => b') ∧
      range b' = range b ∧
      ∀ (t : ℝ) (k : ℤ), (|t - k| ≤ 3 / 32 → b' t = b (F (wcoord t))) ∧
        (|t - 1 / 2 - k| ≤ 3 / 32 → b' t = b (G (wcoord t))) := by
  obtain ⟨j, hj⟩ := exists_shift_alternating (c := fun t => (b t).proj)
    (fun t => congrArg Bundle.TotalSpace.proj (hb.periodic 0 t)) hF.continuous hG.continuous hne
  obtain ⟨σ, hσ, hσ', hσ1, hσF, hσG⟩ := exists_window_parameter hF (hG.add contDiff_const) hF'
    (fun x => by rw [((hG.differentiable (by simp) x).hasDerivAt.add_const (j : ℝ)).deriv]
                 exact hG' x) hj
  have hk : ∀ t (k : ℤ), b (t + k) = b t := fun t k => by
    simpa using Periodic.int_mul (hb.periodic 0) k t
  have hσk : ∀ t (k : ℤ), σ (t + k) = σ t + k := fun t k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ q ih => push_cast at ih ⊢; rw [← add_assoc, hσ1, ih]; ring
    | pred q ih =>
      push_cast at ih ⊢
      have := hσ1 (t + (-(q : ℝ) - 1))
      rw [show t + (-(q : ℝ) - 1) + 1 = t + -(q : ℝ) by ring, ih] at this
      linarith
  refine ⟨fun t => b (σ t), hb.reparam (σ := id) Function.injective_id (u := fun _ => σ)
    (fun _ => hσ) (fun _ t => (hσ' t).ne') (d := fun _ => 1) (fun _ => .inl rfl)
    fun _ => hσ1, (range_comp_subset_range σ b).antisymm ?_, fun t k =>
        ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : ℝ) 1 hσ.continuous
      (show σ 0 + Int.fract (w - σ 0) ∈ Icc (σ 0) (σ 1) by
        have := hσ1 0
        rw [zero_add] at this
        exact ⟨by linarith [Int.fract_nonneg (w - σ 0)],
          by linarith [Int.fract_lt_one (w - σ 0)]⟩)
    refine ⟨t, ?_⟩
    show b (σ t) = b w
    rw [ht, ← hk (σ 0 + Int.fract (w - σ 0)) ⌊w - σ 0⌋, add_assoc, Int.fract_add_floor,
      add_sub_cancel]
  · show b (σ t) = _
    rw [← sub_add_cancel t (k : ℝ), hσk, hk, hσF _ ht, sub_add_cancel, ← wcoord_add_int (t - k) k,
      sub_add_cancel]
  · show b (σ t) = _
    rw [← sub_add_cancel t (k : ℝ), hσk, hk, hσG _ (by rwa [sub_right_comm]), hk, sub_add_cancel,
      ← wcoord_add_int (t - k) k, sub_add_cancel]

end Canon.Skein.DiscPlumbing

end
