import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.BunchSectors
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSides
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.WideTurn

/-!
# The bunch behind the handle up to a hole, as a turned meridian

The half turn about the holes `1` to `i + 1` carries the meridian of the hole `1` to a curve that
runs from the hole `i + 1` under the holes before it and up between the handle and the first
bundle. So the conjugate of an operator adding meridians of the hole `1` by the half turn of the
state space has the sectors of the bunch of legs behind the handle up to the middle of that hole.

## Main results

* `Canon.BHMVPlanar.vector_eq_of_conj_meridianKind`: the conjugate adds the loop round the bunch;
* `Canon.BHMVPlanar.hasBunchSectors_conj_meridianKind`: it has the sectors of the bunch.
-/

noncomputable section

open Set Function
open Canon.PlanarMatching (petalSize)
open Canon.StrandShift (bundleEnd)
open scoped Manifold ContDiff Real

namespace Canon.BHMVPlanar

open Skein.LineKink (Space)
open SegmentSlide (uprightSupport)
open StandardSurface (centreBetween holesTurnSymmetry)

variable {g i : ℕ}

/-- Between the first petal and the second a span lies below its level. -/
theorem legSpan_corridor {a : Fin g → ℕ} {y₀ : ℝ} {x : Space} (hx : x ∈ legSpan a y₀)
    (h₀ : x 0 ∈ Icc (21 / 5 : ℝ) (24 / 5)) : x 1 ≤ y₀ := by
  by_contra! h
  obtain ⟨-, ⟨-, -, hrow⟩ | ⟨j, v, hp⟩⟩ := hx
  · obtain ⟨r, hr⟩ := hrow h
    obtain ⟨m, t, u, rfl⟩ := PlanarMatching.exists_petalPlace a r
    rw [petalRow_place] at hr
    have hm := legX_mem a m u
    simp only [petalCentre, mem_Ioo] at hm
    rcases Nat.eq_zero_or_pos (m : ℕ) with e | e
    · rw [e] at hm; norm_num at hm; cases t <;> linarith [hm.1.2, hm.2.2, h₀.1]
    · have : (1 : ℝ) ≤ (m : ℕ) := by exact_mod_cast e
      cases t <;> linarith [hm.1.1, hm.2.1, h₀.2]
  · obtain ⟨l₁, -⟩ := legX_mem a j v
    obtain ⟨-, r₂⟩ := legX_mem a j v.rev
    have hx0 : x 0 ∈ Icc (legX a j false v) (legX a j true v.rev) := by
      simp only [petalCentre, mem_Ioo] at l₁ r₂
      rcases hp with (⟨e, -⟩ | hp) | ⟨e, -⟩
      · simp only [mem_Icc] at e ⊢; constructor <;> linarith
      · exact (petalCap_cases hp).1
      · simp only [mem_Icc] at e ⊢; constructor <;> linarith
    simp only [petalCentre, mem_Ioo] at l₁ r₂
    rcases Nat.eq_zero_or_pos (j : ℕ) with e | e
    · rw [e] at r₂; norm_num at r₂; linarith [hx0.2, h₀.1]
    · have : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast e
      linarith [hx0.1, h₀.2]

/-- A span reaches at most to the tops of the petals. -/
theorem legSpan_le_top {a : Fin g → ℕ} {y₀ : ℝ} {x : Space} (hx : x ∈ legSpan a y₀) :
    x 1 ≤ 3 / 2 := by
  obtain ⟨-, ⟨-, h, -⟩ | ⟨j, v, hp⟩⟩ := hx
  · linarith [h.2]
  rcases hp with (⟨-, h⟩ | hp) | ⟨-, h⟩
  · linarith [h.2]
  · exact (petalCap_cases hp).2.1.2
  · linarith [h.2]

/-- Under a hole a span lies below its level. -/
theorem legSpan_under_hole {a : Fin g → ℕ} {y₀ : ℝ} {x : Space} (hx : x ∈ legSpan a y₀)
    {k : Fin g} (h₀ : x 0 = petalCentre k) (h₁ : x 1 < 4 / 5) : x 1 ≤ y₀ := by
  by_contra! h
  obtain ⟨-, -, -, -, hrow, -⟩ := legSpan_spec hx
  obtain ⟨r, hr⟩ := hrow h (by linarith)
  have := (petalRow_clear a r).2.2 k
  rw [← hr, h₀] at this
  norm_num at this

/-- Within the middle circle of the annulus the widened turn is at least a quarter. -/
theorem wideTurn_snd_of_le {w : ℝ × ℝ} {m : ℝ} (hm₁ : m ≤ centreBetween 1 (i + 2) - w.1)
    (hm₂ : m ≤ -w.2) (hm : 0 ≤ m)
    (hw : (w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2 ≤
      (wideInner i ^ 2 + wideOuter i ^ 2) / 2) :
    m ≤ (wideTurn i (-1) w).2 := by
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hd : 0 < wideOuter i ^ 2 - wideInner i ^ 2 := by
    simp only [wideOuter, wideInner]; nlinarith
  set t := Real.smoothTransition (((w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2 -
    wideInner i ^ 2) / (wideOuter i ^ 2 - wideInner i ^ 2)) with ht
  have ht₁ : t ≤ 1 / 2 := by
    rw [← smoothTransition_half]
    exact Real.smoothTransition.monotone (by rw [div_le_iff₀ hd]; linarith)
  have ht₀ : 0 ≤ t := Real.smoothTransition.nonneg _
  have hs : 0 ≤ Real.sin (π * (1 - t)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hc : Real.cos (π * (1 - t)) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
  have e : (wideTurn i (-1) w).2 = (centreBetween 1 (i + 2) - w.1) * Real.sin (π * (1 - t)) +
      -w.2 * -Real.cos (π * (1 - t)) := by
    simp only [wideTurn, radialTurn, ← ht]
    push_cast
    rw [show π * -1 * (1 - t) = -(π * (1 - t)) by ring, Real.sin_neg, Real.cos_neg]
    ring
  have h1 : 1 ≤ Real.sin (π * (1 - t)) + -Real.cos (π * (1 - t)) := by
    nlinarith [Real.sin_sq_add_cos_sq (π * (1 - t)), mul_nonneg hs (neg_nonneg.2 hc)]
  rw [e]
  linarith [mul_le_mul_of_nonneg_left h1 hm, mul_le_mul_of_nonneg_right hm₁ hs,
    mul_le_mul_of_nonneg_right hm₂ (neg_nonneg.2 hc)]

/-- Beyond the middle circle of the annulus the widened turn is at most a quarter. -/
theorem wideTurn_snd_of_ge {w : ℝ × ℝ} {m : ℝ} (hm₁ : m ≤ centreBetween 1 (i + 2) - w.1)
    (hm₂ : m ≤ w.2) (hm : 0 ≤ m)
    (hw : (wideInner i ^ 2 + wideOuter i ^ 2) / 2 ≤
      (w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2) :
    m ≤ (wideTurn i (-1) w).2 := by
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hd : 0 < wideOuter i ^ 2 - wideInner i ^ 2 := by
    simp only [wideOuter, wideInner]; nlinarith
  set t := Real.smoothTransition (((w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2 -
    wideInner i ^ 2) / (wideOuter i ^ 2 - wideInner i ^ 2)) with ht
  have ht₁ : 1 / 2 ≤ t := by
    rw [← smoothTransition_half]
    exact Real.smoothTransition.monotone (by rw [le_div_iff₀ hd]; linarith)
  have ht₀ : t ≤ 1 := Real.smoothTransition.le_one _
  have hs : 0 ≤ Real.sin (π * (1 - t)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos (π * (1 - t)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have e : (wideTurn i (-1) w).2 = (centreBetween 1 (i + 2) - w.1) * Real.sin (π * (1 - t)) +
      w.2 * Real.cos (π * (1 - t)) := by
    simp only [wideTurn, radialTurn, ← ht]
    push_cast
    rw [show π * -1 * (1 - t) = -(π * (1 - t)) by ring, Real.sin_neg, Real.cos_neg]
    ring
  have h1 : 1 ≤ Real.sin (π * (1 - t)) + Real.cos (π * (1 - t)) := by
    nlinarith [Real.sin_sq_add_cos_sq (π * (1 - t)), mul_nonneg hs hc]
  rw [e]
  linarith [mul_le_mul_of_nonneg_left h1 hm, mul_le_mul_of_nonneg_right hm₁ hs,
    mul_le_mul_of_nonneg_right hm₂ hc]

/-- The middle circle of the annulus near the corridor between the first two petals. -/
theorem middle_root {v : ℝ} (hv : v ^ 2 ≤ 36 / 25) :
    √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - v ^ 2) ∈
        Ioo (3 * (i : ℝ) / 2 + 6 / 5) (3 * (i : ℝ) / 2 + 9 / 5) ∧
      √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - v ^ 2) ^ 2 =
        (wideInner i ^ 2 + wideOuter i ^ 2) / 2 - v ^ 2 ∧
      0 < (wideInner i ^ 2 + wideOuter i ^ 2) / 2 - v ^ 2 := by
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hlo : (3 * (i : ℝ) / 2 + 6 / 5) ^ 2 < (wideInner i ^ 2 + wideOuter i ^ 2) / 2 - v ^ 2 := by
    rw [wideInner, wideOuter]; nlinarith
  have hpos := lt_of_le_of_lt (sq_nonneg (3 * (i : ℝ) / 2 + 6 / 5)) hlo
  exact ⟨⟨Real.lt_sqrt_of_sq_lt hlo, (Real.sqrt_lt' (by linarith)).2 (by
    rw [wideInner, wideOuter]; nlinarith [sq_nonneg v])⟩, Real.sq_sqrt hpos.le, hpos⟩

/-- On its middle circle the widened turn is a quarter. -/
theorem wideTurn_snd_middle {v : ℝ} (hv : v ^ 2 ≤ 36 / 25) :
    (wideTurn i (-1) (centreBetween 1 (i + 2) -
        √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - v ^ 2), v)).2 =
      √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - v ^ 2) := by
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  simp only [wideTurn, radialTurn, sub_sub_cancel_left, neg_sq, (middle_root hv).2.1,
    sub_add_cancel]
  rw [show ((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - wideInner i ^ 2) /
      (wideOuter i ^ 2 - wideInner i ^ 2) = 1 / 2 by
    rw [div_eq_iff (by rw [wideOuter, wideInner]; nlinarith)]; ring, smoothTransition_half]
  push_cast
  rw [show π * -1 * (1 - 1 / 2) = -(π / 2) by ring]
  simp

/-- Along the level the widened turn is at least a quarter up to the middle circle. -/
theorem wideTurn_snd_level {y₀ y₁ : ℝ} (hy₀ : -(26 / 25) < y₀)
    (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100))) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    101 / 100 ≤ (wideTurn i (-1) ((1 - s) * (centreBetween 1 (i + 2) -
      √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - y₁ ^ 2)) + s * (47 / 10), y₁)).2 := by
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hy : y₁ ^ 2 ≤ (26 / 25) ^ 2 := by nlinarith [hy₁.1, hy₁.2]
  obtain ⟨hr, hr2, -⟩ := middle_root (i := i) (v := y₁) (by linarith)
  set r := √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - y₁ ^ 2)
  set c := centreBetween 1 (i + 2) with hcdef
  have hc : c = 6 + 3 * (i : ℝ) / 2 := centreBetween_one i
  have hle : c - 47 / 10 ≤ r := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hc, wideInner, wideOuter]; nlinarith
  obtain ⟨x, hx, hx₀, hx₁⟩ : ∃ x, (1 - s) * (c - r) + s * (47 / 10) = x ∧ c - r ≤ x ∧ x ≤ 47 / 10 :=
    ⟨_, rfl, by nlinarith [mul_nonneg hs.1 (sub_nonneg.2 hle)],
      by nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hle)]⟩
  rw [hx]
  refine wideTurn_snd_of_le ?_ ?_ (by norm_num) ?_
  · dsimp only; rw [← hcdef, hc]; linarith
  · dsimp only; linarith [hy₁.2]
  · dsimp only
    rw [← hcdef]
    nlinarith [pow_le_pow_left₀ (show 0 ≤ c - x by rw [hc]; linarith)
      (show c - x ≤ r by linarith) 2]

/-- The widened turn keeps the disc of a handlebody holding the holes it turns. -/
theorem sq_wideTurn_lt (hi : i + 2 ≤ g) (n : ℤ) {w : ℝ × ℝ}
    (hw : w.1 ^ 2 + w.2 ^ 2 < (3 * (g : ℝ) + 2) ^ 2) :
    (wideTurn i n w).1 ^ 2 + (wideTurn i n w).2 ^ 2 < (3 * (g : ℝ) + 2) ^ 2 := by
  rcases le_or_gt (wideOuter i ^ 2) ((w.1 - centreBetween 1 (i + 2)) ^ 2 + w.2 ^ 2) with h | h
  · rwa [wideTurn_of_le i n h]
  have hg : (i : ℝ) + 2 ≤ g := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h' : ((wideTurn i n w).1 - centreBetween 1 (i + 2)) ^ 2 + (wideTurn i n w).2 ^ 2 <
      wideOuter i ^ 2 := lt_of_eq_of_lt (sq_radialTurn w) h
  rw [centreBetween_one, wideOuter] at h'
  have hu := abs_lt_of_sq_lt_sq (show ((wideTurn i n w).1 - (6 + 3 * (i : ℝ) / 2)) ^ 2 <
    (3 * (i : ℝ) / 2 + 89 / 50) ^ 2 by nlinarith [sq_nonneg (wideTurn i n w).2]) (by linarith)
  nlinarith [abs_lt.1 hu]

/-- The middle of the hole `i + 1` is the centre of its petal. -/
theorem petalCentre_turned (hi : i + 2 ≤ g + 1) :
    petalCentre (⟨i + 1, by omega⟩ : Fin (g + 1)) = 6 + 3 * (i : ℝ) := by
  simp only [petalCentre]; push_cast; ring

/-- The widened turn carries the point over the hole `1` to that under the hole `i + 1`. -/
theorem wideTurn_one_near {y₀ y₁ : ℝ} (hy₀ : -(26 / 25) < y₀)
    (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100))) : wideTurn i 1 (6, -y₁) = (6 + 3 * (i : ℝ), y₁) := by
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [wideTurn_one_of_le i (by
    rw [centreBetween_one, wideInner]; dsimp only; nlinarith [hy₁.1, hy₁.2]), centreBetween_one]
  ext <;> simp
  ring

section Slides

variable {K : Type*} [Field K] {A : Kˣ} {N Z : ℝ → ℝ}
  (hN : ContDiff ℝ ∞ N) (hN' : ∀ x, 0 < deriv N x) (hZ : ContDiff ℝ ∞ Z)
  (hZ' : ∀ x, 0 < deriv Z x) (hN0 : N (-1) = 0) (hN1 : N 1 = 1) (hZ0 : Z 0 = 1 / 2)
  (hZmem : ∀ x ∈ Icc (-1 : ℝ) 1, Z x ∈ Ioo (0 : ℝ) 1)
  {b : Fin (g + 1) → ℕ} {y₀ y₁ : ℝ} {L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
  (hi : i + 2 ≤ g + 1)
  (hL' : ∀ x ∈ (inSpace L').image, levelMap (wideTurn i 1) x ∈ legSpan b y₀)
  (hy₀ : -(26 / 25) < y₀) (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100)))

include hi hL' hy₁ in
/-- The preimage of a span misses the point over the hole `1` near its level. -/
theorem near_notMem (hy₀' : -(26 / 25) < y₀) :
    ∀ x ∈ (inSpace L').image, (x 0, x 1) ≠ (6, -y₁) := fun x hx e => by
  have h0 : levelMap (wideTurn i 1) x 0 = 6 + 3 * (i : ℝ) := by
    simp [e, wideTurn_one_near (i := i) hy₀' hy₁]
  have h1 : levelMap (wideTurn i 1) x 1 = y₁ := by simp [e, wideTurn_one_near (i := i) hy₀' hy₁]
  have := legSpan_under_hole (hL' x hx) (h0.trans (petalCentre_turned hi).symm)
    (by linarith [hy₁.2])
  linarith [hy₁.1]

include hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hi hL' hy₀ hy₁

/-- The meridian that the operator adds to the preimage of a span, from near the hole `1` to far
beyond the annulus. -/
theorem exists_meridian_far {T : Module.End K (bhmvStateSpace K A [g + 1])}
    (hT : (meridianKind (genera := [g + 1]) 0
      (⟨1, by simp; omega⟩ : Fin [g + 1][((0 : Fin [g + 1].length) : ℕ)])).Adds T) :
    ∃ (X : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])) (κ : ℝ), κ ≠ 0 ∧
      (inSpace X).support =
        uprightSupport N Z (6, -y₁) (6, wideOuter i + 1 / 2) κ ∪ (inSpace L').support ∧
      T (bhmvStateSpace.vector K A L') = bhmvStateSpace.vector K A X := by
  set c := centreBetween 1 (i + 2) with hcdef
  have hc : c = 6 + 3 * (i : ℝ) / 2 := centreBetween_one i
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast (show i + 1 ≤ g by omega)
  have hy : y₁ ^ 2 ≤ (26 / 25) ^ 2 := by nlinarith [hy₁.1, hy₁.2]
  have hhalf : ∀ x ∈ (inSpace L').image, x 2 = 1 / 2 := fun x hx => by
    simpa using (hL' x hx).1
  set Y := wideOuter i + 1 / 2 with hY
  have hY' : Y = 3 * (i : ℝ) / 2 + 57 / 25 := by rw [hY, wideOuter]; ring
  have hcentre := petalCentre_turned (g := g) hi
  exact SegmentSlide.exists_upright_of_adds (κ := meridianKind
      (genera := [g + 1]) 0 (⟨1, by simp; omega⟩ : Fin [g + 1][((0 : Fin [g + 1].length) : ℕ)]))
    hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hhalf rfl hT (h := 6) (p := -y₁) (q := Y)
    (a := -y₀) (b := wideOuter i) (by linarith [hy₁.1]) (by rw [wideOuter]; linarith)
    (by linarith)
    (fun U hU hin => ⟨by simp [hU, holeX]; norm_num, fun t ht => ⟨by
      linarith [(hin t ht).1.1, hy₁.2], by
      obtain ⟨h₁, h₂⟩ := (hin t ht).1
      rw [hY'] at h₂
      simp [holeX]
      nlinarith [hy₁.2], by simpa using (hin t ht).2⟩⟩)
    (fun U _ h₁ h₂ x hx e₀ e₁ _ => by
      refine ⟨h₁ ?_, hhalf x hx ▸ h₂⟩
      replace e₀ : x 0 = 6 := e₀.trans (by simp [holeX]; norm_num)
      have hz := hL' x hx
      have hw0 : wideInner i = 3 * (i : ℝ) / 2 + 17 / 10 := rfl
      rcases le_or_gt ((x 0 - c) ^ 2 + x 1 ^ 2) (wideInner i ^ 2) with hin | hout
      · have hturn := wideTurn_one_of_le i (w := (x 0, x 1)) hin
        have h0 : levelMap (wideTurn i 1) x 0 = 6 + 3 * (i : ℝ) := by
          rw [levelMap_zero, hturn]; dsimp only; rw [e₀, ← hcdef, hc]; ring
        have h1 : levelMap (wideTurn i 1) x 1 = -(x 1) := by simp [hturn]
        have := legSpan_under_hole hz (h0.trans hcentre.symm) (by linarith)
        exact ⟨by linarith, abs_le_of_sq_le_sq' (by rw [wideOuter]; nlinarith)
          (by rw [wideOuter]; linarith) |>.2⟩
      · have hlow : -y₀ ≤ x 1 := by
          rw [e₀, hc, hw0] at hout
          nlinarith
        refine ⟨hlow, ?_⟩
        rcases le_or_gt (wideOuter i ^ 2) ((x 0 - c) ^ 2 + x 1 ^ 2) with ho | ho
        · have htop := legSpan_le_top hz
          simp [wideTurn_of_le i 1 (w := (x 0, x 1)) ho] at htop
          rw [wideOuter]; linarith
        · exact (abs_lt_of_sq_lt_sq' (lt_of_le_of_lt (by nlinarith) ho)
            (by rw [wideOuter]; linarith)).2.le)
    (fun x hx => near_notMem hi hL' hy₁ hy₀ x hx)
    (fun x hx e => by
      have ho : wideOuter i ^ 2 ≤ (x 0 - c) ^ 2 + x 1 ^ 2 := by
        obtain ⟨e₀, e₁⟩ := Prod.ext_iff.1 e
        dsimp only at e₀ e₁
        rw [e₀, e₁, hY', hc, wideOuter]; nlinarith
      have htop := legSpan_le_top (hL' x hx)
      simp [wideTurn_of_le i 1 (w := (x 0, x 1)) ho] at htop
      linarith [(congrArg Prod.snd e : x 1 = Y)])

/-- A slide of the far end, seen in the original frame. -/
theorem exists_slide_far {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (γ : ℝ → ℝ × ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hfree : ∀ s ∈ Icc (0 : ℝ) 1, ((γ s).1 ∈ Icc (21 / 5 : ℝ) (24 / 5) ∧ y₀ < (γ s).2) ∨
      ((γ s).1 ∈ Icc (4 : ℝ) 7 ∧ (γ s).2 = wideOuter i + 1 / 2))
    (hbound : ∀ s ∈ Icc (0 : ℝ) 1, y₀ < (γ s).2 ∧ (γ s).2 ≤ wideOuter i + 1 / 2)
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, 101 / 100 ≤ (wideTurn i (-1) (γ s)).2)
    (X₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]))
    (hX₁ : (inSpace X₁).support =
      uprightSupport N Z (6, -y₁) (wideTurn i (-1) (γ 0)) c₁ ∪ (inSpace L').support) :
    ∃ X₂ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]), (inSpace X₂).support =
      uprightSupport N Z (6, -y₁) (wideTurn i (-1) (γ 1)) c₁ ∪ (inSpace L').support ∧
      bhmvStateSpace.vector K A X₁ = bhmvStateSpace.vector K A X₂ := by
  set c := centreBetween 1 (i + 2) with hcdef
  have hc : c = 6 + 3 * (i : ℝ) / 2 := centreBetween_one i
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast (show i + 1 ≤ g by omega)
  have hy : y₁ ^ 2 ≤ (26 / 25) ^ 2 := by nlinarith [hy₁.1, hy₁.2]
  have hhalf : ∀ x ∈ (inSpace L').image, x 2 = 1 / 2 := fun x hx => by
    simpa using (hL' x hx).1
  set Y := wideOuter i + 1 / 2 with hY
  have hY' : Y = 3 * (i : ℝ) / 2 + 57 / 25 := by rw [hY, wideOuter]; ring
  refine SegmentSlide.exists_slide_vector hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hhalf
    (P := fun _ => (6, -y₁)) (Q := fun s => wideTurn i (-1) (γ s)) contDiff_const
    ((contDiff_wideTurn i (-1)).comp hγ) (fun s hs e => ?_) (fun s hs z hz => ?_)
    (fun s _ x hx => near_notMem hi hL' hy₁ hy₀ x hx) (fun s hs x hx e => ?_) hc₁ hc₁ hX₁
  · have e' : γ s = (6 + 3 * (i : ℝ), y₁) := by
      rw [← (wideTurn_one_near (i := i) hy₀ hy₁), e]
      simpa using (wideTurn_neg_wideTurn i (-1) (γ s)).symm
    rcases hfree s hs with ⟨⟨-, h₁⟩, -⟩ | ⟨-, h₁⟩ <;> rw [e'] at h₁ <;>
      dsimp only at h₁ <;> linarith [hy₁.2]
  · obtain ⟨t, ht, rfl⟩ := (segment_eq_image' ℝ _ _).subset hz
    set q := wideTurn i (-1) (γ s)
    have hq : q.1 ^ 2 + q.2 ^ 2 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 := by
      refine sq_wideTurn_lt (by omega) _ ?_
      push_cast
      obtain ⟨h₁, h₂⟩ := hbound s hs
      rw [hY'] at h₂
      rcases hfree s hs with ⟨⟨h₃, h₄⟩, -⟩ | ⟨⟨h₃, h₄⟩, -⟩ <;> nlinarith
    refine mem_planarRegion.2 ⟨?_, fun k => ?_⟩
    · have hp : (6 : ℝ) ^ 2 + (-y₁) ^ 2 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 := by
        push_cast; nlinarith
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      rcases ht.1.eq_or_lt with e | e
      · simpa [← e] using hp
      · nlinarith [mul_pos e (sub_pos.2 hq), mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 hp).le,
          mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2))
            (add_nonneg (sq_nonneg (q.1 - 6)) (sq_nonneg (q.2 - -y₁)))]
    · have hz2 : 101 / 100 ≤ -y₁ + t * (q.2 - -y₁) := by
        nlinarith [mul_nonneg ht.1 (sub_nonneg.2 (hup s hs)), hy₁.2, ht.2]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      nlinarith [sq_nonneg (6 + t * (q.1 - 6) - 3 * ((k : ℝ) + 1))]
  · have hz := hL' x hx
    have e0 : wideTurn i 1 (x 0, x 1) = γ s := by
      rw [e]; simpa using wideTurn_neg_wideTurn i (-1) (γ s)
    rcases hfree s hs with ⟨h₁, h₂⟩ | ⟨-, h₂⟩
    · have := legSpan_corridor hz (by simpa [e0] using h₁)
      simp [e0] at this
      linarith
    · have := legSpan_le_top hz
      simp [e0, h₂, hY'] at this
      linarith

/-- The far end slides over the top and down to the middle circle of the annulus. -/
theorem exists_meridian_circle {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {X₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
    (hX₀ : (inSpace X₀).support =
      uprightSupport N Z (6, -y₁) (6, wideOuter i + 1 / 2) c₁ ∪ (inSpace L').support) :
    ∃ X₂ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]), (inSpace X₂).support =
      uprightSupport N Z (6, -y₁) (wideTurn i (-1) (centreBetween 1 (i + 2) -
        √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - (6 / 5) ^ 2), 6 / 5)) c₁ ∪
          (inSpace L').support ∧
      bhmvStateSpace.vector K A X₀ = bhmvStateSpace.vector K A X₂ := by
  set c := centreBetween 1 (i + 2) with hcdef
  have hc : c = 6 + 3 * (i : ℝ) / 2 := centreBetween_one i
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hy : y₁ ^ 2 ≤ (26 / 25) ^ 2 := by nlinarith [hy₁.1, hy₁.2]
  set Y := wideOuter i + 1 / 2 with hY
  have hY' : Y = 3 * (i : ℝ) / 2 + 57 / 25 := by rw [hY, wideOuter]; ring
  set M := (wideInner i ^ 2 + wideOuter i ^ 2) / 2 with hM
  set xt := c - √(M - (6 / 5) ^ 2) with hxt
  obtain ⟨ht, ht2, -⟩ := middle_root (i := i) (v := 6 / 5) (by norm_num)
  rw [← hM] at ht ht2
  have hxt' : xt ∈ Icc (21 / 5 : ℝ) (24 / 5) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  -- along the top
  obtain ⟨X₁, hX₁, e₁⟩ := exists_slide_far (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ (fun s => ((1 - s) * 6 + s * xt, Y)) (by fun_prop)
    (fun s hs => .inr ⟨⟨by nlinarith [hs.1, hs.2, hxt'.1], by nlinarith [hs.1, hs.2, hxt'.2]⟩,
      rfl⟩)
    (fun s hs => ⟨by linarith [hy₁.1, hy₁.2], le_rfl⟩)
    (fun s hs => by
      rw [wideTurn_of_le i _ (by
        dsimp only
        rw [hY', wideOuter]
        nlinarith [sq_nonneg ((1 - s) * 6 + s * xt - centreBetween 1 (i + 2))])]
      dsimp only
      linarith)
    X₀ (by
      rw [wideTurn_of_le i _ (by
        dsimp only
        rw [hY', wideOuter]
        nlinarith [sq_nonneg ((1 - 0) * 6 + 0 * xt - centreBetween 1 (i + 2))])]
      simpa using hX₀)
  -- down to the middle circle
  obtain ⟨X₂, hX₂, e₂⟩ := exists_slide_far (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ (fun s => (xt, (1 - s) * Y + s * (6 / 5))) (by fun_prop)
    (fun s hs => .inl ⟨hxt', by dsimp only; nlinarith [hs.1, hs.2, hy₁.2, hy₁.1]⟩)
    (fun s hs => ⟨by dsimp only; nlinarith [hs.1, hs.2, hy₁.2, hy₁.1],
      by dsimp only; nlinarith [hs.1, hs.2]⟩)
    (fun s hs => by
      have hv : 6 / 5 ≤ (1 - s) * Y + s * (6 / 5) := by nlinarith [hs.1, hs.2]
      refine le_trans (by norm_num : (101 / 100 : ℝ) ≤ 6 / 5)
        (wideTurn_snd_of_ge (by dsimp only; rw [← hcdef]; linarith [ht.1]) hv (by norm_num) ?_)
      dsimp only
      rw [← hcdef, hxt, sub_sub_cancel_left, neg_sq, ht2, ← hM]
      nlinarith)
    X₁ (by simpa using hX₁)
  exact ⟨X₂, by simpa using hX₂, e₁.trans e₂⟩

/-- The far end slides round the middle circle and to the level between the first two petals. -/
theorem exists_meridian_level {c₁ : ℝ} (hc₁ : c₁ ≠ 0)
    {X₂ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
    (hX₂ : (inSpace X₂).support =
      uprightSupport N Z (6, -y₁) (wideTurn i (-1) (centreBetween 1 (i + 2) -
        √((wideInner i ^ 2 + wideOuter i ^ 2) / 2 - (6 / 5) ^ 2), 6 / 5)) c₁ ∪
          (inSpace L').support) :
    ∃ X₄ : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1]), (inSpace X₄).support =
      uprightSupport N Z (6, -y₁) (wideTurn i (-1) (47 / 10, y₁)) c₁ ∪ (inSpace L').support ∧
      bhmvStateSpace.vector K A X₂ = bhmvStateSpace.vector K A X₄ := by
  set c := centreBetween 1 (i + 2) with hcdef
  have hc : c = 6 + 3 * (i : ℝ) / 2 := centreBetween_one i
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hy : y₁ ^ 2 ≤ (26 / 25) ^ 2 := by nlinarith [hy₁.1, hy₁.2]
  set Y := wideOuter i + 1 / 2 with hY
  have hY' : Y = 3 * (i : ℝ) / 2 + 57 / 25 := by rw [hY, wideOuter]; ring
  set M := (wideInner i ^ 2 + wideOuter i ^ 2) / 2 with hM
  set xt := c - √(M - (6 / 5) ^ 2) with hxt
  obtain ⟨ht, ht2, -⟩ := middle_root (i := i) (v := 6 / 5) (by norm_num)
  rw [← hM] at ht ht2
  have hxt' : xt ∈ Icc (21 / 5 : ℝ) (24 / 5) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set xb := c - √(M - y₁ ^ 2) with hxb
  obtain ⟨hb, hb2, -⟩ := middle_root (i := i) (v := y₁) (by linarith)
  rw [← hM] at hb hb2
  have hxb' : xb ∈ Icc (21 / 5 : ℝ) (24 / 5) := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  -- round to the level
  set ψ : ℝ → ℝ := fun s => (y₁ + 6 / 5) / 2 + (6 / 5 - y₁) / 2 * Real.cos (π * s) with hψ
  have hψb : ∀ s, ψ s ∈ Icc y₁ (6 / 5) := fun s => by
    simp only [hψ, mem_Icc]
    constructor <;> nlinarith [Real.neg_one_le_cos (π * s), Real.cos_le_one (π * s), hy₁.2]
  have hψ2 : ∀ s, ψ s ^ 2 ≤ 36 / 25 := fun s => by nlinarith [(hψb s).1, (hψb s).2, hy₁.1]
  obtain ⟨X₃, hX₃, e₃⟩ := exists_slide_far (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ (fun s => (c - √(M - ψ s ^ 2), ψ s))
    ((contDiff_const.sub (ContDiff.sqrt (by fun_prop) fun s =>
      (middle_root (i := i) (hψ2 s)).2.2.ne')).prodMk
      (by fun_prop))
    (fun s hs => .inl ⟨⟨by dsimp only; linarith [(middle_root (i := i) (hψ2 s)).1.2],
      by dsimp only; linarith [(middle_root (i := i) (hψ2 s)).1.1]⟩,
      lt_of_lt_of_le hy₁.1 (hψb s).1⟩)
    (fun s hs => ⟨lt_of_lt_of_le hy₁.1 (hψb s).1, by dsimp only; linarith [(hψb s).2]⟩)
    (fun s hs => by
      obtain ⟨hr, hr2, -⟩ := middle_root (i := i) (hψ2 s)
      have e := wideTurn_snd_middle (i := i) (hψ2 s)
      rw [← hM, ← hcdef] at e
      rw [e]
      linarith [hr.1])
    X₂ (by
      have e : ψ 0 = 6 / 5 := by simp [hψ]; ring
      simpa [e, ← hxt] using hX₂)
  -- along the level
  obtain ⟨X₄, hX₄, e₄⟩ := exists_slide_far (A := A) hN hN' hZ hZ' hN0 hN1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ (fun s => ((1 - s) * xb + s * (47 / 10), y₁)) (by fun_prop)
    (fun s hs => .inl ⟨⟨by dsimp only; nlinarith [hs.1, hs.2, hxb'.1],
      by dsimp only; nlinarith [hs.1, hs.2, hxb'.2]⟩, hy₁.1⟩)
    (fun s hs => ⟨hy₁.1, by dsimp only; linarith [hy₁.2]⟩)
    (fun s hs => le_trans (by norm_num) (wideTurn_snd_level hy₀ hy₁ hs))
    X₃ (by
      have e : ψ 1 = y₁ := by simp [hψ]; ring
      simpa [e, ← hxb] using hX₃)
  exact ⟨X₄, by simpa using hX₄, e₃.trans e₄⟩

end Slides

variable {K : Type*} [Field K] {A : Kˣ} {δ : K} {h : ℕ} {a : Fin g → ℕ} {N Z : ℝ → ℝ}
  (hN : ContDiff ℝ ∞ N) (hN' : ∀ x, 0 < deriv N x) (hZ : ContDiff ℝ ∞ Z)
  (hZ' : ∀ x, 0 < deriv Z x) (hN0 : N (-1) = 0) (hN1 : N 1 = 1) (hZ0 : Z 0 = 1 / 2)
  (hZmem : ∀ x ∈ Icc (-1 : ℝ) 1, Z x ∈ Ioo (0 : ℝ) 1) {y₀ y₁ u₀ u₁ : ℝ}
  {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
include hN hN' hZ hZ' hN0 hN1 hZ0 hZmem

/-- **The turned meridian.** The conjugate by the half turn of an operator adding meridians of the
hole `1` adds the loop of the window round the legs behind the handle up to the middle of the
hole `i + 1`. -/
theorem vector_eq_of_conj_meridianKind (hi : i + 2 ≤ g + 1)
    (hL : (inSpace L).image ⊆ legSpan (Fin.cons h a) y₀)
    {T : Module.End K (bhmvStateSpace K A [g + 1])}
    (hT : (meridianKind (genera := [g + 1]) 0
      (⟨1, by simp; omega⟩ : Fin [g + 1][((0 : Fin [g + 1].length) : ℕ)])).Adds T)
    (hy₀ : -(26 / 25) < y₀) (hy₁ : y₁ ∈ Ioo y₀ (-(101 / 100))) (hu : u₀ < u₁)
    (hu' : u₀ ∈ Ioo (3 / 2 : ℝ) (3 * (g + 1 : ℕ) + 3 / 2) ∧
      u₁ ∈ Ioo (3 / 2 : ℝ) (3 * (g + 1 : ℕ) + 3 / 2))
    (hcut : ∀ r : Fin (petalSize (Fin.cons h a : Fin (g + 1) → ℕ)),
      ((r : ℕ) < h + h → petalRow (Fin.cons h a) r < u₀) ∧
      (h + h ≤ r → u₀ < petalRow (Fin.cons h a) r) ∧
      ((r : ℕ) < h + h + bundleEnd a (2 * i + 1) → petalRow (Fin.cons h a) r < u₁) ∧
      (h + h + bundleEnd a (2 * i + 1) ≤ r → u₁ < petalRow (Fin.cons h a) r))
    {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {X : FramedLink (𝓡 3) (standardHandlebodyUnion [g + 1])}
    (hX : (inSpace X).support = uprightSupport N Z (u₀, y₁) (u₁, y₁) c₀ ∪ (inSpace L).support) :
    let S := (holesTurnSymmetry (g + 1) (show 1 < i + 2 by omega) hi 1).stateEquiv K A
    (S.toLinearMap * T * S.symm.toLinearMap) (bhmvStateSpace.vector K A L) =
      bhmvStateSpace.vector K A X := by
  intro S
  set c := centreBetween 1 (i + 2) with hcdef
  have hc : c = 6 + 3 * (i : ℝ) / 2 := centreBetween_one i
  have hi₁ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hig : (i : ℝ) + 1 ≤ g := by exact_mod_cast (show i + 1 ≤ g by omega)
  have hy : y₁ ^ 2 ≤ (26 / 25) ^ 2 := by nlinarith [hy₁.1, hy₁.2]
  obtain ⟨L', hL's, hL'i, hSL'⟩ := exists_wideTurn_preimage (R := K) (A := A) hi L
  have hL' : ∀ x ∈ (inSpace L').image, levelMap (wideTurn i 1) x ∈
      legSpan (Fin.cons h a : Fin (g + 1) → ℕ) y₀ :=
    fun x hx => hL (hL'i ▸ mem_image_of_mem _ hx)
  have hcentre := petalCentre_turned (g := g) hi
  -- the loop starts with the shape that the turn carries to the final one
  set N₀ : ℝ → ℝ := fun t => 1 - N (-t) with hN₀
  have hN₀s : ContDiff ℝ ∞ N₀ := contDiff_const.sub (hN.comp contDiff_neg)
  have hN₀' : ∀ t, 0 < deriv N₀ t := fun t => by
    have hd : HasDerivAt N₀ (-(deriv N (-t) * -1)) t :=
      ((hN.differentiable (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).neg)).const_sub 1
    rw [hd.deriv, mul_neg_one, neg_neg]
    exact hN' _
  have hN₀0 : N₀ (-1) = 0 := by simp [N₀, hN1]
  have hN₀1 : N₀ 1 = 1 := by simp [N₀, hN0]
  obtain ⟨X₀, c₁, hc₁, hX₀, hT₀⟩ :=
    exists_meridian_far hN₀s hN₀' hZ hZ' hN₀0 hN₀1 hZ0 hZmem hi hL' hy₀ hy₁ hT
  obtain ⟨X₂, hX₂, e₂⟩ := exists_meridian_circle (A := A) hN₀s hN₀' hZ hZ' hN₀0 hN₀1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ hX₀
  obtain ⟨X₄, hX₄, e₄⟩ := exists_meridian_level (A := A) hN₀s hN₀' hZ hZ' hN₀0 hN₀1 hZ0 hZmem
    hi hL' hy₀ hy₁ hc₁ hX₂
  -- to the original
  have hfar : wideTurn i (-1) (47 / 10, y₁) = (73 / 10 + 3 * (i : ℝ), -y₁) := by
    have hin : (73 / 10 + 3 * (i : ℝ) - c) ^ 2 + (-y₁) ^ 2 ≤ wideInner i ^ 2 := by
      rw [hc, wideInner]; nlinarith
    have e := wideTurn_one_of_le i (w := (73 / 10 + 3 * (i : ℝ), -y₁)) hin
    rw [← hcdef, hc, show (2 * (6 + 3 * (i : ℝ) / 2) - (73 / 10 + 3 * (i : ℝ)), - -y₁) =
      ((47 / 10, y₁) : ℝ × ℝ) by (ext <;> simp); ring] at e
    rw [← e, wideTurn_neg_wideTurn]
  obtain ⟨X', hX', -, hSX'⟩ := exists_wideTurn_vector (R := K) (A := A) hi 1 X₄
  have hrev : (inSpace X').support =
      uprightSupport N Z (47 / 10, y₁) (6 + 3 * (i : ℝ), y₁) (-c₁) ∪ (inSpace L).support := by
    rw [hX', hX₄, image_union, hL's, tangentMap_wideTurn_uprightSupport hN₀' hN₀0 hN₀1
      (by rw [← hcdef, hc, wideInner]; dsimp only; nlinarith)
      (by rw [hfar]; dsimp only
          rw [← hcdef, hc, wideInner]; nlinarith),
      ← SegmentSlide.uprightSupport_reverse N₀]
    simp only [hN₀, neg_neg, sub_sub_cancel, hfar,
      ← hcdef, hc]
    congr 2 <;> ext <;> simp <;> ring
  have hb' : (Fin.cons h a : Fin (g + 1) → ℕ) ⟨0, by omega⟩ = h := rfl
  have hmid := sum_Iio_cons_add h a ⟨i, by omega⟩
  show S (T (S.symm _)) = _
  rw [← hSL', LinearEquiv.symm_apply_apply, hT₀, e₂, e₄, hSX']
  refine vector_eq_of_level hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hL hy₁ (by linarith) (by omega)
    (v₀ := 47 / 10) (v₁ := 6 + 3 * (i : ℝ)) (by linarith) hu
    ⟨⟨by norm_num, by push_cast; linarith⟩, by linarith, by push_cast; linarith⟩
    ⟨⟨by linarith [hu'.1.1], hu'.1.2.le⟩, by linarith [hu'.2.1], hu'.2.2.le⟩
    (fun r hr => ?_) (fun r hr => ?_) (neg_ne_zero.2 hc₁) hc₀ hrev hX
  · obtain ⟨-, s₁, s₂, s₃⟩ := petalRow_bundles (Fin.cons h a : Fin (g + 1) → ℕ) ⟨0, by omega⟩ r
    rw [show ∑ m ∈ Finset.Iio (⟨0, by omega⟩ : Fin (g + 1)),
      2 * (Fin.cons h a : Fin (g + 1) → ℕ) m = 0 from
        Finset.sum_eq_zero fun m hm => absurd (Finset.mem_Iio.1 hm) (Nat.not_lt_zero _), hb',
      zero_add] at s₁ s₂ s₃
    simp only [petalCentre, mem_Ioo] at s₁ s₂ s₃
    norm_num at s₁ s₂ s₃
    rcases lt_or_ge (r : ℕ) (h + h) with hr' | hr'
    · have hlt : petalRow (Fin.cons h a) r < 47 / 10 := by
        rcases lt_or_ge (r : ℕ) h with h' | h'
        · linarith [(s₁ h').2]
        · linarith [(s₂ h' hr').2]
      rcases mem_uIcc.1 hr with h' | h'
      · linarith [h'.1]
      · linarith [h'.1, (hcut r).1 hr']
    · have hgt : 47 / 10 < petalRow (Fin.cons h a) r := by
        obtain ⟨t₀, t₁, t₂, t₃⟩ :=
          petalRow_bundles (Fin.cons h a : Fin (g + 1) → ℕ) ⟨1, by omega⟩ r
        rw [show Finset.Iio (⟨1, by omega⟩ : Fin (g + 1)) = {⟨0, by omega⟩} by
          ext m
          rw [Finset.mem_Iio, Finset.mem_singleton, Fin.ext_iff, ← Fin.val_fin_lt]
          simp,
          Finset.sum_singleton, hb'] at t₀ t₁ t₂ t₃
        simp only [petalCentre, mem_Ioo] at t₁ t₂ t₃
        norm_num at t₁ t₂ t₃
        rcases lt_or_ge (r : ℕ) (2 * h + (Fin.cons h a : Fin (g + 1) → ℕ) ⟨1, by omega⟩) with
          h₁ | h₁
        · linarith [(t₁ (by omega) h₁).1]
        rcases lt_or_ge (r : ℕ) (2 * h + (Fin.cons h a : Fin (g + 1) → ℕ) ⟨1, by omega⟩ +
          (Fin.cons h a : Fin (g + 1) → ℕ) ⟨1, by omega⟩) with h₂ | h₂
        · linarith [(t₂ h₁ h₂).1]
        · linarith [t₃ h₂]
      rcases mem_uIcc.1 hr with h' | h'
      · linarith [h'.2, (hcut r).2.1 hr']
      · linarith [h'.2]
  · obtain ⟨s₀, s₁, s₂, s₃⟩ :=
      petalRow_bundles (Fin.cons h a : Fin (g + 1) → ℕ) ⟨i + 1, by omega⟩ r
    set o := ∑ m ∈ Finset.Iio (⟨i + 1, by omega⟩ : Fin (g + 1)),
      2 * (Fin.cons h a : Fin (g + 1) → ℕ) m
    set p := (Fin.cons h a : Fin (g + 1) → ℕ) ⟨i + 1, by omega⟩
    replace hmid : o + p = h + h + bundleEnd a (2 * i + 1) := hmid
    rw [hcentre] at s₀ s₁ s₂ s₃
    rcases lt_or_ge (r : ℕ) (h + h + bundleEnd a (2 * i + 1)) with hr' | hr'
    · have hlt : petalRow (Fin.cons h a) r < 6 + 3 * (i : ℝ) := by
        rcases lt_or_ge (r : ℕ) o with h' | h'
        · linarith [s₀ h']
        · linarith [(s₁ h' (by omega)).2]
      rcases mem_uIcc.1 hr with h' | h'
      · linarith [h'.1]
      · linarith [h'.1, (hcut r).2.2.1 hr']
    · have hgt : 6 + 3 * (i : ℝ) < petalRow (Fin.cons h a) r := by
        rcases lt_or_ge (r : ℕ) (o + p + p) with h' | h'
        · linarith [(s₂ (by omega) h').1]
        · linarith [s₃ h']
      rcases mem_uIcc.1 hr with h' | h'
      · linarith [h'.2, (hcut r).2.2.2 hr']
      · linarith [h'.2]

omit hN hN' hZ hZ' hN0 hN1 hZ0 hZmem in
/-- **The turned bunch.** The conjugate by the half turn of an operator adding meridians of the
hole `1` has the sectors of the bunch behind the handle up to the middle of the hole `i + 1`. -/
theorem hasBunchSectors_conj_meridianKind (hi : i + 2 ≤ g + 1)
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {T : Module.End K (bhmvStateSpace K A [g + 1])}
    (hT : (meridianKind (genera := [g + 1]) 0
      (⟨1, by simp; omega⟩ : Fin [g + 1][((0 : Fin [g + 1].length) : ℕ)])).Adds T)
    (h : ℕ) (a : Fin g → ℕ) :
    let S := (holesTurnSymmetry (g + 1) (show 1 < i + 2 by omega) hi 1).stateEquiv K A
    HasBunchSectors δ (S.toLinearMap * T * S.symm.toLinearMap) (Fin.cons h a) (h + h)
      (bundleEnd a (2 * i + 1)) := by
  intro S
  exact hasBunchSectors_of_vector_eq (by omega) hδA hδ
    fun N Z hN hN' hZ hZ' hN0 hN1 hZ0 hZm y₀ y₁ u₀ u₁ c₀ L X hL hy₀ hy₁ hu hu' hcut hc₀ hX =>
      vector_eq_of_conj_meridianKind hN hN' hZ hZ' hN0 hN1 hZ0 hZm hi hL hT hy₀ hy₁ hu hu'
        hcut hc₀ hX

end Canon.BHMVPlanar

end
