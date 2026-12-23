/-
Turning the holes of the page of an open book.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Quotient

/-!
# Turning the holes of the page

A framing of the components of a closed pure braid which differs from the blackboard framing by
integers turns the holes of the page of its open book while the page sweeps the 3-sphere.

## Main definitions

* `ReshetikhinTuraev.BookValue.holeTurn κ t`: the page turned about the hole `k` by the angle
  `-2π κ k t`, inside the disc of radius `1 / 12` about the slot.

## Main results

* `ReshetikhinTuraev.BookValue.holeTurn_neg`: the inverse map.
* `ReshetikhinTuraev.BookValue.holeTurn_mem_page_iff`: it is a map of the page.
* `ReshetikhinTuraev.BookValue.continuousOn_holeTurn`: it is continuous.
-/

open scoped ContDiff
open Complex (I)
open Set DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace ReshetikhinTuraev.BookValue

variable {n : ℕ} (κ : Fin n → ℤ)

/-- The part of the full turn at a distance from a slot: `1` near the hole, `0` far from it. -/
def turnProfile (d : ℝ) : ℝ :=
  1 - Real.smoothTransition (60 * d - 4)

theorem turnProfile_of_le {d : ℝ} (h : d ≤ 1 / 15) : turnProfile d = 1 := by
  rw [turnProfile, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem turnProfile_of_ge {d : ℝ} (h : 1 / 12 ≤ d) : turnProfile d = 0 := by
  rw [turnProfile, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem contDiff_turnProfile : ContDiff ℝ ∞ turnProfile :=
  contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- The rotation of a circle about the slot `k` at the time `t`. -/
def turnFactor (k : Fin n) (t d : ℝ) : ℂ :=
  Complex.exp (((-(2 * Real.pi * κ k * t * turnProfile d) : ℝ) : ℂ) * I)

theorem norm_turnFactor (k : Fin n) (t d : ℝ) : ‖turnFactor κ k t d‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem turnFactor_of_ge (k : Fin n) (t : ℝ) {d : ℝ} (h : 1 / 12 ≤ d) : turnFactor κ k t d = 1 := by
  simp [turnFactor, turnProfile_of_ge h]

theorem turnFactor_neg_mul (k : Fin n) (t d : ℝ) :
    turnFactor κ k (-t) d * turnFactor κ k t d = 1 := by
  rw [turnFactor, turnFactor, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- **The page turned about its holes**: near the slot `k` the rotation by `-2π κ k t`, the
identity off the discs of radius `1 / 12` about the slots. -/
def holeTurn (t : ℝ) (p : ℂ) : ℂ :=
  p + ∑ k : Fin n, (turnFactor κ k t ‖p - k.val‖ - 1) * (p - k.val)

theorem holeTurn_of_far {t : ℝ} {p : ℂ} (h : ∀ k : Fin n, 1 / 12 ≤ ‖p - k.val‖) :
    holeTurn κ t p = p := by
  rw [holeTurn, Finset.sum_eq_zero fun k _ => by rw [turnFactor_of_ge κ k t (h k), sub_self,
    zero_mul], add_zero]

theorem holeTurn_of_near {t : ℝ} {p : ℂ} {k : Fin n} (h : ‖p - k.val‖ ≤ 1 / 2) :
    holeTurn κ t p = k.val + turnFactor κ k t ‖p - k.val‖ * (p - k.val) := by
  rw [holeTurn, Finset.sum_eq_single k (fun j _ hj => by
    rw [turnFactor_of_ge κ j t, sub_self, zero_mul]
    have := norm_sub_slot_ge h (j := j.val) fun e => hj (Fin.ext e)
    linarith) fun hk => absurd (Finset.mem_univ k) hk]
  ring

theorem norm_holeTurn_sub {t : ℝ} {p : ℂ} {k : Fin n} (h : ‖p - k.val‖ ≤ 1 / 2) :
    ‖holeTurn κ t p - k.val‖ = ‖p - k.val‖ := by
  rw [holeTurn_of_near κ h, add_sub_cancel_left, norm_mul, norm_turnFactor, one_mul]

theorem holeTurn_zero (p : ℂ) : holeTurn κ 0 p = p := by
  simp [holeTurn, turnFactor]

/-- Turning back undoes the turn. -/
theorem holeTurn_neg (t : ℝ) (p : ℂ) : holeTurn κ (-t) (holeTurn κ t p) = p := by
  by_cases h : ∃ k : Fin n, ‖p - k.val‖ < 1 / 12
  · obtain ⟨k, hk⟩ := h
    have hk' : ‖p - k.val‖ ≤ 1 / 2 := by linarith
    have e := norm_holeTurn_sub κ (t := t) hk'
    rw [holeTurn_of_near κ (k := k) (t := -t) (e.trans_le hk'), e, holeTurn_of_near κ hk',
      add_sub_cancel_left, ← mul_assoc, turnFactor_neg_mul, one_mul]
    ring
  · push Not at h
    rw [holeTurn_of_far κ h, holeTurn_of_far κ h]

theorem holeTurn_turn_neg (t : ℝ) (p : ℂ) : holeTurn κ t (holeTurn κ (-t) p) = p := by
  simpa using holeTurn_neg κ (-t) p

theorem holeTurn_injective (t : ℝ) : Function.Injective (holeTurn κ t) :=
  Function.LeftInverse.injective (holeTurn_neg κ t)

/-- The distances from the slots, as far as they are small, do not change. -/
theorem norm_holeTurn_sub_lt_iff {t r : ℝ} (hr : r ≤ 1 / 2) {p : ℂ} {k : Fin n} :
    ‖holeTurn κ t p - k.val‖ < r ↔ ‖p - k.val‖ < r := by
  constructor
  · intro h
    have e := norm_holeTurn_sub κ (t := -t) (h.le.trans hr)
    rw [holeTurn_neg] at e
    rwa [e]
  · intro h
    rwa [norm_holeTurn_sub κ (h.le.trans hr)]

theorem norm_holeTurn_sub_le_iff {t r : ℝ} (hr : r ≤ 1 / 2) {p : ℂ} {k : Fin n} :
    ‖holeTurn κ t p - k.val‖ ≤ r ↔ ‖p - k.val‖ ≤ r := by
  constructor
  · intro h
    have e := norm_holeTurn_sub κ (t := -t) (h.trans hr)
    rw [holeTurn_neg] at e
    rwa [e]
  · intro h
    rwa [norm_holeTurn_sub κ (h.trans hr)]

theorem holeTurn_of_norm_add_nine {t : ℝ} {p : ℂ} (h : n + 9 ≤ ‖p + 9‖) : holeTurn κ t p = p :=
  holeTurn_of_far κ fun k => by
    by_contra hk
    exact (norm_add_nine_lt_of_near (p := p) (k := k) (by linarith [not_le.1 hk])).not_ge h

theorem norm_holeTurn_add_nine_lt_iff {t : ℝ} {p : ℂ} :
    ‖holeTurn κ t p + 9‖ < n + 9 ↔ ‖p + 9‖ < n + 9 := by
  constructor
  · intro h
    by_contra hp
    rw [holeTurn_of_norm_add_nine κ (not_lt.1 hp)] at h
    exact hp h
  · intro h
    by_contra hp
    have := holeTurn_of_norm_add_nine κ (t := -t) (not_lt.1 hp)
    rw [holeTurn_neg] at this
    rw [← this] at hp
    exact hp h

/-- **The turn is a map of the page.** -/
theorem holeTurn_mem_page_iff {t : ℝ} {p : ℂ} : holeTurn κ t p ∈ page n ↔ p ∈ page n := by
  have h₁ : ‖holeTurn κ t p + 9‖ ≤ n + 9 ↔ ‖p + 9‖ ≤ n + 9 := by
    rcases lt_or_ge ‖p + 9‖ (n + 9) with h | h
    · exact iff_of_true ((norm_holeTurn_add_nine_lt_iff κ).2 h).le h.le
    · rw [holeTurn_of_norm_add_nine κ h]
  have h₂ : ∀ k : Fin n, 1 / 20 ≤ ‖holeTurn κ t p - k.val‖ ↔ 1 / 20 ≤ ‖p - k.val‖ := fun k => by
    rw [← not_lt, ← not_lt, norm_holeTurn_sub_lt_iff κ (by norm_num)]
  simp only [page, mem_ofPred_eq, h₁, h₂]

theorem forall_lt_norm_holeTurn_sub_iff {t : ℝ} {p : ℂ} :
    (∀ k : Fin n, 1 / 20 < ‖holeTurn κ t p - k.val‖) ↔ ∀ k : Fin n, 1 / 20 < ‖p - k.val‖ :=
  forall_congr' fun k => by
    rw [← not_le, ← not_le, norm_holeTurn_sub_le_iff κ (by norm_num)]

/-- The turn is smooth in the time and the point together, off the slots. -/
theorem contDiffAt_holeTurn {x : ℂ × ℝ} (h : ∀ k : Fin n, x.1 ≠ k.val) :
    ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => holeTurn κ y.2 y.1) x := by
  refine contDiffAt_fst.add (ContDiffAt.sum fun k _ => ?_)
  have hn : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => ‖y.1 - k.val‖) x :=
    (contDiffAt_fst.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 (h k))
  refine (ContDiffAt.sub ?_ contDiffAt_const).mul (contDiffAt_fst.sub contDiffAt_const)
  refine ContDiffAt.cexp (ContDiffAt.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    (ContDiffAt.neg ?_)) contDiffAt_const)
  exact ((contDiffAt_const.mul contDiffAt_snd).mul (contDiff_turnProfile.contDiffAt.comp x hn))

theorem continuousOn_holeTurn :
    ContinuousOn (fun y : ℂ × ℝ => holeTurn κ y.2 y.1) (page n ×ˢ univ) := fun _ hy =>
  (contDiffAt_holeTurn κ (ne_slot_of_mem_page hy.1)).continuousAt.continuousWithinAt

end ReshetikhinTuraev.BookValue

end
