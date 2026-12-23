import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Rounded chords

A chord between two points of the circle of radius `3/4` is continued at either end, outside the
circle and within a short distance, by a smooth turn into a given outward direction, at constant
speed at the ends. The curve obtained is immersed and injective, lies inside the circle exactly
along the segment, and reversed is the curve of the reversed chord.
-/

noncomputable section

open Set Filter Real
open scoped RealInnerProductSpace ContDiff Topology

namespace Canon.Skein.BandModel

/-- The cutoff that is `0` up to `-2/3` and `1` from `-1/3` on. -/
def turnCutoff (x : ℝ) : ℝ := smoothTransition (3 * x + 2)

/-- An increasing change of time of the unit interval onto `[A, B]`, with constant speeds `σ` and
`ρ` in the first and in the last third. -/
def pieceTime (A B σ ρ τ : ℝ) : ℝ :=
  A + σ * τ * (1 - smoothTransition (3 * τ - 1)) +
    smoothTransition (3 * τ - 1) * (B - A - ρ * (1 - τ))

/-- The rounded chord from `a`, where it leaves towards `n`, to `b`, where it leaves towards `m`:
the segment for times in `[0, 1]`, turned into straight lines within the times `δ` and `ε` beyond
it. -/
def chordPath (a b n m : Plane) (δ ε s : ℝ) : Plane :=
  a + s • (b - a) + (s * (1 - turnCutoff (s / δ))) • (-(‖b - a‖ • n) - (b - a)) +
    ((s - 1) * (1 - turnCutoff ((1 - s) / ε))) • (‖b - a‖ • m - (b - a))

section Time

variable {A B σ ρ τ : ℝ}

/-- The cutoff vanishes up to `-2/3`. -/
lemma turnCutoff_of_le {x : ℝ} (h : x ≤ -(2 / 3)) : turnCutoff x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The cutoff is one from `-1/3` on. -/
lemma turnCutoff_of_ge {x : ℝ} (h : -(1 / 3) ≤ x) : turnCutoff x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The cutoff takes values in the unit interval. -/
lemma turnCutoff_mem (x : ℝ) : 0 ≤ turnCutoff x ∧ turnCutoff x ≤ 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- In the first third the time runs at speed `σ`. -/
lemma pieceTime_start (A B σ ρ : ℝ) (h : τ ≤ 1 / 3) : pieceTime A B σ ρ τ = A + σ * τ := by
  simp [pieceTime, smoothTransition.zero_of_nonpos (show 3 * τ - 1 ≤ 0 by linarith)]

/-- In the last third the time runs at speed `ρ`. -/
lemma pieceTime_end (A B σ ρ : ℝ) (h : 2 / 3 ≤ τ) :
    pieceTime A B σ ρ τ = B - ρ * (1 - τ) := by
  simp [pieceTime, smoothTransition.one_of_one_le (show 1 ≤ 3 * τ - 1 by linarith)]
  ring

/-- Reversed time is the time with the speeds exchanged. -/
lemma pieceTime_reverse (A B C σ ρ τ : ℝ) :
    pieceTime (C - B) (C - A) ρ σ τ = C - pieceTime A B σ ρ (1 - τ) := by
  have h : smoothTransition (3 * (1 - τ) - 1) = 1 - smoothTransition (3 * τ - 1) := by
    rw [← smoothTransition_one_sub]; congr 1; ring
  simp only [pieceTime, h]
  ring

/-- The piece time depends smoothly on all its arguments. -/
lemma contDiff_pieceTime : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
    pieceTime p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ × ℝ => smoothTransition (3 * p.2.2.2.2 - 1) :=
    smoothTransition.contDiff.comp (by fun_prop)
  unfold pieceTime
  fun_prop

/-- The piece time increases, and stays between its ends, when the interval is longer than the sum
of the speeds. -/
lemma pieceTime_spec (hσ : 0 < σ) (hρ : 0 < ρ) (hlen : σ + ρ < B - A) :
    (∀ τ ∈ Icc (0 : ℝ) 1, 0 < deriv (pieceTime A B σ ρ) τ) ∧
      StrictMonoOn (pieceTime A B σ ρ) (Icc 0 1) ∧
      ∀ τ ∈ Ico (0 : ℝ) 1, A ≤ pieceTime A B σ ρ τ ∧ pieceTime A B σ ρ τ < B := by
  set u : ℝ → ℝ := fun τ => smoothTransition (3 * τ - 1)
  have hu : ContDiff ℝ ∞ u := smoothTransition.contDiff.comp (by fun_prop)
  have hder : ∀ τ, HasDerivAt (pieceTime A B σ ρ)
      (σ * (1 - u τ) + ρ * u τ + deriv u τ * (B - A - ρ * (1 - τ) - σ * τ)) τ := by
    intro τ
    have h := (hu.differentiable (by simp) τ).hasDerivAt
    have h1 : HasDerivAt (fun t => σ * t) σ τ := hasDerivAt_const_mul σ
    have h2 : HasDerivAt (fun t => B - A - ρ * (1 - t)) ρ τ := by
      simpa using (((hasDerivAt_id τ).const_sub 1).const_mul ρ).const_sub (B - A)
    refine (((h1.mul (h.const_sub 1)).const_add A).add (h.mul h2)).congr_deriv ?_
    ring
  have hpos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < deriv (pieceTime A B σ ρ) τ := by
    intro τ hτ
    rw [(hder τ).deriv]
    have h₁ : 0 ≤ u τ := smoothTransition.nonneg _
    have h₂ : u τ ≤ 1 := smoothTransition.le_one _
    have h₃ : 0 ≤ deriv u τ := Monotone.deriv_nonneg fun a b hab =>
      smoothTransition.monotone (by linarith)
    have h₄ : 0 ≤ B - A - ρ * (1 - τ) - σ * τ := by nlinarith [hτ.1, hτ.2]
    have := mul_nonneg h₃ h₄
    rcases eq_or_lt_of_le h₂ with h | h
    · rw [h]; nlinarith
    · nlinarith [mul_pos hσ (sub_pos.2 h), mul_nonneg hρ.le h₁]
  have hmono : StrictMonoOn (pieceTime A B σ ρ) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun τ _ => (hder τ).continuousAt.continuousWithinAt)
      fun τ hτ => hpos τ (interior_subset hτ)
  refine ⟨hpos, hmono, fun τ hτ => ⟨?_, ?_⟩⟩
  · have := hmono.monotoneOn ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self hτ) hτ.1
    rwa [pieceTime_start _ _ _ _ (by norm_num), mul_zero, add_zero] at this
  · have := hmono (Ico_subset_Icc_self hτ) (right_mem_Icc.2 zero_le_one) hτ.2
    rwa [pieceTime_end A B σ ρ (τ := 1) (by norm_num), sub_self, mul_zero, sub_zero] at this

end Time

/-- Two vectors of one length which are not opposite vanish in a combination only if its
coefficients sum to zero. -/
lemma add_eq_zero_of_smul_add_smul {w₁ w₂ : Plane} {α β : ℝ} (h : ‖w₁‖ = ‖w₂‖)
    (hne : w₁ + w₂ ≠ 0) (he : α • w₁ + β • w₂ = 0) : α + β = 0 := by
  have hw : ‖w₁‖ ≠ 0 := fun h0 => hne (by
    have e₁ : w₁ = 0 := norm_eq_zero.1 h0
    have e₂ : w₂ = 0 := norm_eq_zero.1 (h ▸ h0)
    rw [e₁, e₂, add_zero])
  have habs : |α| = |β| := by
    have := congrArg norm (eq_neg_of_add_eq_zero_left he)
    rw [norm_neg, norm_smul, norm_smul, ← h] at this
    exact mul_right_cancel₀ hw this
  rcases abs_eq_abs.1 habs with rfl | rfl
  · rw [← smul_add] at he
    rw [(smul_eq_zero.1 he).resolve_right hne, add_zero]
  · exact neg_add_cancel β

/-- The data of a chord between two distinct points of the circle with outward unit directions. -/
structure IsChordData (a b n m : Plane) : Prop where
  ne : a ≠ b
  norm_start : ‖a‖ = 3 / 4
  norm_finish : ‖b‖ = 3 / 4
  norm_dir_start : ‖n‖ = 1
  norm_dir_finish : ‖m‖ = 1
  outward_start : 0 < ⟪a, n⟫
  outward_finish : 0 < ⟪b, m⟫

namespace IsChordData

variable {a b n m : Plane} {δ ε s : ℝ}

/-- The data of the reversed chord. -/
lemma symm (h : IsChordData a b n m) : IsChordData b a m n :=
  ⟨h.ne.symm, h.norm_finish, h.norm_start, h.norm_dir_finish, h.norm_dir_start, h.outward_finish,
    h.outward_start⟩

end IsChordData

variable {a b n m : Plane} {δ ε s : ℝ}

/-- The reversed rounded chord. -/
lemma chordPath_reverse (a b n m : Plane) (δ ε s : ℝ) :
    chordPath b a m n ε δ (1 - s) = chordPath a b n m δ ε s := by
  simp only [chordPath, norm_sub_rev a b, sub_sub_cancel]
  module

/-- Before the second turn the rounded chord only depends on the first. -/
lemma chordPath_eq_left (hε : 0 < ε) (hs : s ≤ 1 + ε / 3) : chordPath a b n m δ ε s =
    a + (s * (1 - turnCutoff (s / δ))) • -(‖b - a‖ • n) +
      (s * turnCutoff (s / δ)) • (b - a) := by
  rw [chordPath, turnCutoff_of_ge (x := (1 - s) / ε) (by rw [le_div_iff₀ hε]; linarith)]
  module

/-- On the unit interval the rounded chord is the segment. -/
lemma chordPath_segment (hδ : 0 < δ) (hε : 0 < ε) (hs : s ∈ Icc (0 : ℝ) 1) :
    chordPath a b n m δ ε s = a + s • (b - a) := by
  rw [chordPath_eq_left hε (by linarith [hs.2]),
    turnCutoff_of_ge (le_trans (by norm_num) (div_nonneg hs.1 hδ.le))]
  module

/-- Beyond the first turn the rounded chord is straight. -/
lemma chordPath_start (hδ : 0 < δ) (hε : 0 < ε) (hs : s ≤ -(2 * δ / 3)) :
    chordPath a b n m δ ε s = a + (-s * ‖b - a‖) • n := by
  rw [chordPath_eq_left hε (by linarith),
    turnCutoff_of_le (x := s / δ) (by rw [div_le_iff₀ hδ]; linarith)]
  module

namespace IsChordData

variable (h : IsChordData a b n m) (hδ : 0 < δ) (hε : 0 < ε)
include h

omit hδ hε in
/-- The first turn does not go back along the chord. -/
lemma turn_ne_zero : -(‖b - a‖ • n) + (b - a) ≠ 0 := fun he => by
  have hb : b = a + ‖b - a‖ • n :=
    sub_eq_zero.1 (by rw [← he]; abel)
  have h2 := norm_add_sq_real a (‖b - a‖ • n)
  rw [← hb, h.norm_finish, h.norm_start, real_inner_smul_right, norm_smul, h.norm_dir_start,
    norm_norm, mul_one] at h2
  have hD : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h.ne.symm)
  nlinarith [mul_pos hD h.outward_start]

omit hδ hε in
/-- Both directions of the first turn have one length. -/
lemma norm_turn : ‖-(‖b - a‖ • n)‖ = ‖b - a‖ := by
  rw [norm_neg, norm_smul, h.norm_dir_start, norm_norm, mul_one]

omit hδ hε in
/-- The first point makes a negative product with the chord. -/
lemma inner_start_neg : ⟪a, b - a⟫ < 0 := by
  have hD : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h.ne.symm)
  have h2 := norm_add_sq_real a (b - a)
  rw [add_sub_cancel, h.norm_finish, h.norm_start] at h2
  nlinarith

include hε in
/-- Before the segment the rounded chord is outside the circle, near the first point. -/
lemma norm_gt_of_neg (hs : s < 0) :
    3 / 4 < ‖chordPath a b n m δ ε s‖ ∧
      ‖chordPath a b n m δ ε s - a‖ ≤ -s * ‖b - a‖ := by
  obtain ⟨c₀, c₁⟩ := turnCutoff_mem (s / δ)
  set c := turnCutoff (s / δ)
  set v := (1 - c) • -(‖b - a‖ • n) + c • (b - a) with hv
  have e : chordPath a b n m δ ε s = a + s • v := by
    rw [chordPath_eq_left hε (by linarith), hv]; module
  have hD : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h.ne.symm)
  have hav : ⟪a, v⟫ < 0 := by
    rw [hv, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_right,
      real_inner_smul_right]
    have h₁ := mul_pos hD h.outward_start
    have h₂ := h.inner_start_neg
    rcases eq_or_lt_of_le c₀ with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [mul_neg_of_pos_of_neg h0 h₂, mul_nonneg (sub_nonneg.2 c₁) h₁.le]
  refine ⟨?_, ?_⟩
  · rw [e]
    have h2 := norm_add_sq_real a (s • v)
    rw [real_inner_smul_right, h.norm_start] at h2
    nlinarith [mul_pos_of_neg_of_neg hs hav, sq_nonneg ‖s • v‖, norm_nonneg (a + s • v)]
  · rw [e, add_sub_cancel_left, norm_smul, Real.norm_of_nonpos hs.le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by linarith)
    rw [norm_smul, norm_smul, h.norm_turn, Real.norm_of_nonneg c₀,
      Real.norm_of_nonneg (sub_nonneg.2 c₁)]
    linarith

omit hε in
/-- After the segment the rounded chord is outside the circle, near the last point. -/
lemma norm_gt_of_one_lt (hδ : 0 < δ) (hs : 1 < s) :
    3 / 4 < ‖chordPath a b n m δ ε s‖ ∧
      ‖chordPath a b n m δ ε s - b‖ ≤ (s - 1) * ‖b - a‖ := by
  have := h.symm.norm_gt_of_neg (δ := ε) hδ (show 1 - s < 0 by linarith)
  rw [chordPath_reverse, norm_sub_rev a b, neg_sub] at this
  exact this

omit hδ hε in
/-- Inside the segment the chord is inside the circle. -/
lemma norm_segment_lt (hs : s ∈ Ioo (0 : ℝ) 1) : ‖a + s • (b - a)‖ < 3 / 4 := by
  have hD : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h.ne.symm)
  have h2 := norm_add_sq_real a (b - a)
  rw [add_sub_cancel, h.norm_finish, h.norm_start] at h2
  have h3 := norm_add_sq_real a (s • (b - a))
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs.1.le, h.norm_start, mul_pow] at h3
  by_contra hle
  have := pow_le_pow_left₀ (by norm_num) (not_lt.1 hle) 2
  have h4 : s * ((3 / 4 : ℝ) ^ 2) = s * ((3 / 4) ^ 2 + 2 * ⟪a, b - a⟫ + ‖b - a‖ ^ 2) :=
    congrArg (s * ·) h2
  nlinarith [mul_pos (mul_pos hs.1 (sub_pos.2 hs.2)) (pow_pos hD 2)]

include hδ hε in
/-- The rounded chord is immersed. -/
lemma deriv_ne_zero (s : ℝ) : deriv (chordPath a b n m δ ε) s ≠ 0 := by
  -- it is enough to treat the times before the second turn
  suffices key : ∀ {a b n m : Plane} {δ ε : ℝ}, IsChordData a b n m → 0 < ε →
      ∀ s < 1 + ε / 3, ∃ v ≠ 0, HasDerivAt (chordPath a b n m δ ε) v s by
    rcases lt_or_ge s (1 + ε / 3) with hs | hs
    · obtain ⟨v, hv, hd⟩ := key h hε s hs
      rwa [hd.deriv]
    · obtain ⟨v, hv, hd⟩ := key (δ := ε) h.symm hδ (1 - s) (by linarith)
      have e : chordPath a b n m δ ε = fun u => chordPath b a m n ε δ (1 - u) :=
        funext fun u => (chordPath_reverse a b n m δ ε u).symm
      have hd' : HasDerivAt (fun u => chordPath b a m n ε δ (1 - u)) ((-1 : ℝ) • v) s :=
        hd.scomp s ((hasDerivAt_id s).const_sub 1)
      rw [e, hd'.deriv]
      simpa using hv
  intro a b n m δ ε h hε s hs
  have hc : DifferentiableAt ℝ (fun u => turnCutoff (u / δ)) s := by
    unfold turnCutoff
    exact ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).comp s (by fun_prop)
  obtain ⟨c', hc'⟩ : ∃ c', HasDerivAt (fun u => turnCutoff (u / δ)) c' s := ⟨_, hc.hasDerivAt⟩
  refine ⟨_, ?_, ((((hasDerivAt_id s).mul (hc'.const_sub 1)).smul_const
    (-(‖b - a‖ • n))).const_add a |>.add (((hasDerivAt_id s).mul hc').smul_const (b - a)))
    |>.congr_of_eventuallyEq ?_⟩
  · intro h0
    have := add_eq_zero_of_smul_add_smul h.norm_turn h.turn_ne_zero h0
    simp at this
    linarith
  · filter_upwards [gt_mem_nhds hs] with u hu
    exact chordPath_eq_left hε hu.le

include hδ hε in
/-- The rounded chord does not meet itself. -/
lemma injOn (hsum : δ + ε < 1) : InjOn (chordPath a b n m δ ε) (Icc (-δ) (1 + ε)) := by
  have hD : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h.ne.symm)
  have key : ∀ {a b n m : Plane} {δ ε : ℝ}, IsChordData a b n m → 0 < ε →
      ∀ s t, s ≤ 1 → t ≤ 1 → chordPath a b n m δ ε s = chordPath a b n m δ ε t → s = t := by
    intro a b n m δ ε h hε s t hs ht he
    rw [chordPath_eq_left hε (by linarith), chordPath_eq_left hε (by linarith)] at he
    set cs := turnCutoff (s / δ)
    set ct := turnCutoff (t / δ)
    have := add_eq_zero_of_smul_add_smul h.norm_turn h.turn_ne_zero
      (α := s * (1 - cs) - t * (1 - ct)) (β := s * cs - t * ct) (by
        rw [← sub_eq_zero] at he
        rw [← he]
        module)
    linarith
  have far : ∀ s t, s ∈ Icc (-δ) (1 + ε) → t ∈ Icc (-δ) (1 + ε) → s < 0 → 1 < t →
      chordPath a b n m δ ε s ≠ chordPath a b n m δ ε t := by
    intro s t hs ht hs0 ht1 he
    have h₁ := (h.norm_gt_of_neg (δ := δ) hε hs0).2
    have h₂ := (h.norm_gt_of_one_lt (ε := ε) hδ ht1).2
    rw [he] at h₁
    have h₃ := norm_sub_le_norm_sub_add_norm_sub b (chordPath a b n m δ ε t) a
    rw [norm_sub_rev b (chordPath a b n m δ ε t)] at h₃
    nlinarith [hs.1, ht.2]
  intro s hs t ht he
  by_cases hs1 : s ≤ 1
  · by_cases ht1 : t ≤ 1
    · exact key h hε s t hs1 ht1 he
    · rcases lt_or_ge s 0 with hs0 | hs0
      · exact absurd he (far s t hs ht hs0 (not_le.1 ht1))
      · have := key h.symm hδ (1 - s) (1 - t) (by linarith) (by linarith [not_le.1 ht1])
          (by rw [chordPath_reverse, chordPath_reverse]; exact he)
        linarith
  · by_cases ht0 : t < 0
    · exact absurd he.symm (far t s ht hs ht0 (not_le.1 hs1))
    · have := key h.symm hδ (1 - s) (1 - t)
          (by linarith [not_le.1 hs1]) (by linarith [not_lt.1 ht0])
        (by rw [chordPath_reverse, chordPath_reverse]; exact he)
      linarith

end IsChordData

end Canon.Skein.BandModel
