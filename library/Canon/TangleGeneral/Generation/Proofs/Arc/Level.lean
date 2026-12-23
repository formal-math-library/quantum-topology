import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Sign
import Mathlib.Topology.Order.IntermediateValue

/-!
# Levels of a height and signed parameters

The level of a height in a span, seen from a height in it, runs affinely to `1` at the upper edge
and to `-1` at the lower one. For a function of the time with at most one critical time, at level
`0`, the level times the sign of the derivative increases strictly. The signed root is the
parameter whose profile `v² / (1 + v²)`, with the sign of `v`, is a given number in `(-1, 1)`.

## Main definitions

* `TangleGeneral.Generation.level`, `signedRoot`, `signedProfile`.

## Main results

* `TangleGeneral.Generation.strictMonoOn_sign_deriv_mul`: the signed level increases.
-/

open Set

noncomputable section

namespace TangleGeneral.Generation

/-- The level of `h` in the span from `a` to `b`, seen from `h₀`. -/
def level (a h₀ b h : ℝ) : ℝ :=
  max (h - h₀) 0 / (b - h₀) + min (h - h₀) 0 / (h₀ - a)

section Level

variable {a h₀ b h : ℝ}

/-- Above the given height the level is the ratio to the upper edge. -/
theorem level_of_le (hh : h₀ ≤ h) : level a h₀ b h = (h - h₀) / (b - h₀) := by
  simp [level, hh]

/-- Below it the level is the ratio to the lower edge. -/
theorem level_of_ge (hh : h ≤ h₀) : level a h₀ b h = (h - h₀) / (h₀ - a) := by
  simp [level, hh]

/-- The given height has level `0`. -/
@[simp]
theorem level_self : level a h₀ b h₀ = 0 := by simp [level]

/-- The level increases strictly. -/
theorem strictMono_level (ha : a < h₀) (hb : h₀ < b) : StrictMono (level a h₀ b) := by
  intro x y hxy
  rcases le_total h₀ x with hx | hx
  · rw [level_of_le hx, level_of_le (hx.trans hxy.le)]
    exact (div_lt_div_iff_of_pos_right (by linarith)).2 (by linarith)
  · rcases le_total h₀ y with hy | hy
    · rw [level_of_ge hx, level_of_le hy]
      rcases eq_or_lt_of_le hx with rfl | hx'
      · simpa using div_pos (sub_pos.2 hxy) (sub_pos.2 hb)
      · exact (div_neg_of_neg_of_pos (sub_neg.2 hx') (sub_pos.2 ha)).trans_le
          (div_nonneg (sub_nonneg.2 hy) (sub_pos.2 hb).le)
    · rw [level_of_ge hx, level_of_ge hy]
      exact (div_lt_div_iff_of_pos_right (by linarith)).2 (by linarith)

/-- The lower edge has level `-1`. -/
theorem level_lower (ha : a < h₀) : level a h₀ b a = -1 := by
  rw [level_of_ge ha.le, div_eq_iff (sub_pos.2 ha).ne']
  ring

/-- The upper edge has level `1`. -/
theorem level_upper (hb : h₀ < b) : level a h₀ b b = 1 := by
  rw [level_of_le hb.le, div_self (sub_pos.2 hb).ne']

/-- The levels in the span lie in `(-1, 1)`. -/
theorem abs_level_lt_one (ha : a < h₀) (hb : h₀ < b) (hh : h ∈ Ioo a b) :
    |level a h₀ b h| < 1 := by
  rw [abs_lt, ← level_lower (b := b) ha]
  exact ⟨strictMono_level ha hb hh.1, (strictMono_level ha hb hh.2).trans_le (level_upper hb).le⟩

/-- Heights of small level are away from the edges. -/
theorem mem_Icc_of_abs_level_le (ha : a < h₀) (hb : h₀ < b) {ρ : ℝ}
    (hh : |level a h₀ b h| ≤ ρ) : h ∈ Icc (h₀ - ρ * (h₀ - a)) (h₀ + ρ * (b - h₀)) := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hh
  rw [abs_le] at hh
  rcases le_total h₀ h with hx | hx
  · rw [level_of_le hx, div_le_iff₀ (sub_pos.2 hb)] at hh
    exact ⟨by nlinarith [mul_nonneg hρ (sub_pos.2 ha).le], by linarith [hh.2]⟩
  · rw [level_of_ge hx, le_div_iff₀ (sub_pos.2 ha)] at hh
    exact ⟨by linarith [hh.1], by nlinarith [mul_nonneg hρ (sub_pos.2 hb).le]⟩

/-- The level moves continuously with the span and the heights. -/
theorem continuous_level {X : Type*} [TopologicalSpace X] {A H₀ B H : X → ℝ} (hA : Continuous A)
    (hH₀ : Continuous H₀) (hB : Continuous B) (hH : Continuous H) (ha : ∀ x, A x < H₀ x)
    (hb : ∀ x, H₀ x < B x) : Continuous fun x => level (A x) (H₀ x) (B x) (H x) :=
  ((hH.sub hH₀).max continuous_const).div (hB.sub hH₀) (fun x => (sub_pos.2 (hb x)).ne')
    |>.add (((hH.sub hH₀).min continuous_const).div (hH₀.sub hA) fun x => (sub_pos.2 (ha x)).ne')

end Level

/-- **The signed level increases.** For a function with continuous derivative on an interval,
which vanishes at one time at most, and an increasing function of its values which vanishes
there, the product of the sign of the derivative and the latter increases strictly. -/
theorem strictMonoOn_sign_deriv_mul {H H' r : ℝ → ℝ} {J : Set ℝ} (hJ : J.OrdConnected)
    (hd : ∀ a ∈ J, HasDerivAt H (H' a) a) (hH' : ContinuousOn H' J) (hr : StrictMono r)
    (hzero : ∀ a ∈ J, H' a = 0 → r (H a) = 0)
    (huniq : ∀ a ∈ J, ∀ b ∈ J, H' a = 0 → H' b = 0 → a = b) :
    StrictMonoOn (fun a => Real.sign (H' a) * r (H a)) J := by
  have key : ∀ a ∈ J, ∀ b ∈ J, a < b → (∀ u ∈ Ioo a b, H' u ≠ 0) →
      Real.sign (H' a) * r (H a) < Real.sign (H' b) * r (H b) := by
    intro a ha b hb hab hne
    have hsub : Icc a b ⊆ J := hJ.out ha hb
    have hcH : ContinuousOn H (Icc a b) :=
      fun u hu => (hd u (hsub hu)).continuousAt.continuousWithinAt
    obtain ⟨m, hm⟩ := exists_between hab
    have hside : ∀ u ∈ Icc a b, H' u ≠ 0 → 0 < H' u * H' m := by
      intro u hu hu0
      by_contra hle
      obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc
        (hH'.mono ((uIcc_subset_Icc hu (Ioo_subset_Icc_self hm)).trans hsub))
        (show (0 : ℝ) ∈ uIcc (H' u) (H' m) from by
          rcases lt_or_gt_of_ne (hne m hm) with h | h
          · exact mem_uIcc.2 (Or.inr ⟨h.le, by nlinarith⟩)
          · exact mem_uIcc.2 (Or.inl ⟨by nlinarith, h.le⟩))
      rcases mem_uIcc.1 hw with h | h
      · rcases eq_or_lt_of_le h.1 with rfl | h'
        · exact hu0 hw0
        · exact hne w ⟨hu.1.trans_lt h', h.2.trans_lt hm.2⟩ hw0
      · rcases eq_or_lt_of_le h.2 with rfl | h'
        · exact hu0 hw0
        · exact hne w ⟨hm.1.trans_le h.1, h'.trans_le hu.2⟩ hw0
    have hval : ∀ u ∈ Icc a b, Real.sign (H' u) * r (H u) = Real.sign (H' m) * r (H u) := by
      intro u hu
      by_cases h0 : H' u = 0
      · simp [hzero u (hsub hu) h0]
      · have h := hside u hu h0
        rcases lt_or_gt_of_ne (hne m hm) with hm' | hm'
        · rw [Real.sign_of_neg (by nlinarith : H' u < 0), Real.sign_of_neg hm']
        · rw [Real.sign_of_pos (by nlinarith : 0 < H' u), Real.sign_of_pos hm']
    rw [hval a (left_mem_Icc.2 hab.le), hval b (right_mem_Icc.2 hab.le)]
    have hderiv : ∀ u ∈ interior (Icc a b), 0 < deriv H u * H' m := fun u hu => by
      rw [interior_Icc] at hu
      rw [(hd u (hsub (Ioo_subset_Icc_self hu))).deriv]
      exact hside u (Ioo_subset_Icc_self hu) (hne u hu)
    rcases lt_or_gt_of_ne (hne m hm) with hm' | hm'
    · have hmono := strictAntiOn_of_deriv_neg (convex_Icc a b) hcH fun u hu => by
        nlinarith [hderiv u hu]
      rw [Real.sign_of_neg hm']
      linarith [hr (hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab)]
    · have hmono := strictMonoOn_of_deriv_pos (convex_Icc a b) hcH fun u hu => by
        nlinarith [hderiv u hu]
      rw [Real.sign_of_pos hm', one_mul, one_mul]
      exact hr (hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab)
  intro a ha b hb hab
  by_cases hc : ∃ c ∈ Ioo a b, H' c = 0
  · obtain ⟨c, hc, hc0⟩ := hc
    have hcJ : c ∈ J := hJ.out ha hb (Ioo_subset_Icc_self hc)
    exact (key a ha c hcJ hc.1 fun u hu h0 => hu.2.ne
      (huniq u (hJ.out ha hcJ (Ioo_subset_Icc_self hu)) c hcJ h0 hc0)).trans
        (key c hcJ b hb hc.2 fun u hu h0 => hu.1.ne'
          (huniq u (hJ.out hcJ hb (Ioo_subset_Icc_self hu)) c hcJ h0 hc0))
  · exact key a ha b hb hab fun u hu h0 => hc ⟨u, hu, h0⟩

/-- The parameter of a signed profile. -/
def signedRoot (t : ℝ) : ℝ :=
  √(max t 0 / (1 - |t|)) - √(max (-t) 0 / (1 - |t|))

/-- The profile of a parameter with its sign. -/
def signedProfile (v : ℝ) : ℝ :=
  v * |v| / (1 + v ^ 2)

/-- The root of a positive number. -/
theorem signedRoot_of_nonneg {t : ℝ} (ht : 0 ≤ t) : signedRoot t = √(t / (1 - t)) := by
  simp [signedRoot, ht, abs_of_nonneg ht]

/-- The root is odd. -/
theorem signedRoot_neg (t : ℝ) : signedRoot (-t) = -signedRoot t := by
  simp [signedRoot]

/-- The signed profile is odd. -/
theorem signedProfile_neg (v : ℝ) : signedProfile (-v) = -signedProfile v := by
  simp [signedProfile, neg_div]

/-- The parameter `0`. -/
@[simp]
theorem signedRoot_zero : signedRoot 0 = 0 := by simp [signedRoot]

/-- The signed profile of the parameter of a number in `(-1, 1)` is the number. -/
theorem signedProfile_signedRoot {t : ℝ} (ht : |t| < 1) : signedProfile (signedRoot t) = t := by
  wlog ht₀ : 0 ≤ t generalizing t
  · have h := this (t := -t) (by rwa [abs_neg]) (by linarith)
    rwa [signedRoot_neg, signedProfile_neg, neg_inj] at h
  rw [abs_lt] at ht
  have h1 : 0 < 1 - t := by linarith [ht.2]
  rw [signedRoot_of_nonneg ht₀, signedProfile, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.mul_self_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The parameter moves continuously in `(-1, 1)`. -/
theorem continuousOn_signedRoot : ContinuousOn signedRoot {t | |t| < 1} := by
  have h : ∀ t ∈ {t : ℝ | |t| < 1}, 1 - |t| ≠ 0 := fun t (ht : |t| < 1) => (sub_pos.2 ht).ne'
  unfold signedRoot
  fun_prop (disch := assumption)

/-- The parameter increases strictly in `(-1, 1)`. -/
theorem strictMonoOn_signedRoot : StrictMonoOn signedRoot {t | |t| < 1} := by
  intro t ht u hu htu
  by_contra hle
  rw [not_lt] at hle
  have key : ∀ v w : ℝ, v ≤ w → signedProfile v ≤ signedProfile w := by
    intro v w hvw
    rw [signedProfile, signedProfile, div_le_div_iff₀ (by positivity) (by positivity)]
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv, abs_of_nonneg (hv.trans hvw)]
      nlinarith
    · rcases le_total 0 w with hw | hw
      · rw [abs_of_nonpos hv, abs_of_nonneg hw]
        nlinarith [mul_nonneg (mul_nonneg hw hw) (sq_nonneg v), mul_nonneg hw hw,
          mul_nonneg (neg_nonneg.2 hv) (neg_nonneg.2 hv), sq_nonneg w, sq_nonneg v]
      · rw [abs_of_nonpos hv, abs_of_nonpos hw]
        nlinarith
  have := key _ _ hle
  rw [signedProfile_signedRoot hu, signedProfile_signedRoot ht] at this
  linarith

end TangleGeneral.Generation
