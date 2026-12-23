import Canon.Other.Proofs.Lemmas.Skein.BandModel.ChordPath
import Canon.Other.Proofs.Lemmas.Skein.BandModel.PlaneChart
import Canon.Other.Proofs.Lemmas.Skein.Layers.SmoothingGraph

/-!
# Straightening a bent chord

A smoothing arc at a crossing continues along the two halves of the crossing chords to two ports.
This bent chord is joined to the straight chord between the ports through curves that stay in the
triangle of the crossing and the ports, with turns at the ports like those of rounded chords.
-/

noncomputable section

open Set Filter Function Real
open scoped RealInnerProductSpace ContDiff Topology

namespace Canon.Skein.BandModel

/-- A chord bent at `centre`, from `centre + len • dir` to `centre + len' • dir'`, over a
distance `size` from the bend. -/
structure Bend where
  /-- The point at which the chord is bent. -/
  centre : Plane
  /-- The direction of the first half. -/
  dir : Plane
  /-- The direction of the second half. -/
  dir' : Plane
  /-- The length of the first half, in units of its direction. -/
  len : ℝ
  /-- The length of the second half, in units of its direction. -/
  len' : ℝ
  /-- The size of the bend. -/
  size : ℝ

namespace Bend

variable (B : Bend)

/-- The first end. -/
def start : Plane := B.centre + B.len • B.dir

/-- The last end. -/
def finish : Plane := B.centre + B.len' • B.dir'

/-- The same chord from the other end. -/
def reverse : Bend := ⟨B.centre, B.dir', B.dir, B.len', B.len, B.size⟩

/-- The position along the bend at the time `u`. -/
def along (u : ℝ) : ℝ := B.len - (B.len + B.len') * u

/-- The distance from the diagonal of the straight chord at a position along the bend. -/
def straightWidth (σ : ℝ) : ℝ :=
  (2 * B.len * B.len' + (B.len - B.len') * σ) / (B.len + B.len')

/-- The distance from the diagonal of the curve at the stage `s`. -/
def width (s σ : ℝ) : ℝ :=
  (1 - s) * (B.size * smoothingWidth (σ / B.size)) + s * B.straightWidth σ

/-- The curve at the stage `s`: the smoothing arc with its two straight halves at the stage `0`,
the straight chord at the stage `1`. -/
def path (s u : ℝ) : Plane :=
  B.centre + ((B.width s (B.along u) + B.along u) / 2) • B.dir +
    ((B.width s (B.along u) - B.along u) / 2) • B.dir'

/-- The velocity at the first end. -/
def startVel (s : ℝ) : Plane :=
  (1 - s) • (-(B.len + B.len') • B.dir) + s • (B.finish - B.start)

/-- The curve at the stage `s` turned into the outward directions at both ends within the times
`δ` and `ε`, at the speeds it has at its ends. -/
def turnedPath (n m : Plane) (δ ε s u : ℝ) : Plane :=
  B.path s u + (u * (1 - turnCutoff (u / δ))) • (-(‖B.startVel s‖ • n) - B.startVel s) +
    ((u - 1) * (1 - turnCutoff ((1 - u) / ε))) •
      (‖B.reverse.startVel s‖ • m + B.reverse.startVel s)

/-- The conditions on a bend: its ends lie on the circle, the middle inside, and the bend is
small. -/
structure IsValid : Prop where
  size_pos : 0 < B.size
  size_le : B.size ≤ B.len / 2
  size_le' : B.size ≤ B.len' / 2
  indep : area B.dir B.dir' ≠ 0
  norm_centre : ‖B.centre‖ < 3 / 4
  norm_start : ‖B.start‖ = 3 / 4
  norm_finish : ‖B.finish‖ = 3 / 4

variable {B}

/-- Reversed time gives the reversed curve. -/
lemma path_reverse (s u : ℝ) :
    B.reverse.path s (1 - u) = B.path s u := by
  have h1 : B.reverse.along (1 - u) = -B.along u := by
    simp only [along, reverse]; ring
  have h2 : B.reverse.width s (-B.along u) = B.width s (B.along u) := by
    have ha : smoothingWidth (-B.along u / B.size) = smoothingWidth (B.along u / B.size) := by
      simp only [smoothingWidth, neg_div, neg_sq]
    have hS : B.reverse.straightWidth (-B.along u) = B.straightWidth (B.along u) := by
      simp only [straightWidth, reverse]
      rw [add_comm B.len' B.len]
      congr 1
      ring
    simp only [width, hS]
    simp only [reverse, ha]
  simp only [path, h1, h2]
  simp only [reverse]
  module

/-- Reversed time gives the reversed turned curve. -/
lemma turnedPath_reverse (n m : Plane) (δ ε s u : ℝ) :
    B.reverse.turnedPath m n ε δ s (1 - u) = B.turnedPath n m δ ε s u := by
  have h : B.reverse.reverse = B := rfl
  simp only [turnedPath, path_reverse, h, sub_sub_cancel]
  module

namespace IsValid

variable (h : B.IsValid)
include h

/-- The lengths are positive. -/
lemma len_pos : 0 < B.len ∧ 0 < B.len' := by
  constructor <;> linarith [h.size_pos, h.size_le, h.size_le']

/-- The reversed bend is valid. -/
lemma symm : B.reverse.IsValid := by
  refine ⟨h.size_pos, h.size_le', h.size_le, ?_, h.norm_centre, h.norm_finish, h.norm_start⟩
  intro h0
  apply h.indep
  simp only [reverse, area] at h0 ⊢
  linarith

/-- Before the bend the curve is straight. -/
lemma path_eq_start (s : ℝ) {u : ℝ} (hu : B.size / 2 ≤ B.along u) :
    B.path s u = B.start + u • B.startVel s := by
  have hne : B.len + B.len' ≠ 0 := by linarith [h.len_pos.1, h.len_pos.2]
  have hw : B.size * smoothingWidth (B.along u / B.size) = B.along u := by
    rw [smoothingWidth_of_half_le_abs, abs_of_nonneg
        (div_nonneg (by linarith [h.size_pos]) h.size_pos.le),
      mul_div_cancel₀ _ h.size_pos.ne']
    rw [abs_of_nonneg (div_nonneg (by linarith [h.size_pos]) h.size_pos.le),
      le_div_iff₀ h.size_pos]
    linarith
  have hS : B.straightWidth (B.along u) = B.len + u * (B.len' - B.len) := by
    rw [straightWidth, div_eq_iff hne, along]; ring
  rw [path, width, hw, hS]
  simp only [startVel, start, finish, along]
  module

/-- At the last stage the curve is the straight chord. -/
lemma path_one (u : ℝ) : B.path 1 u = B.start + u • (B.finish - B.start) := by
  have hne : B.len + B.len' ≠ 0 := by linarith [h.len_pos.1, h.len_pos.2]
  have hS : B.straightWidth (B.along u) = B.len + u * (B.len' - B.len) := by
    rw [straightWidth, div_eq_iff hne, along]; ring
  rw [path, width, hS]
  simp only [start, finish, along]
  module

/-- At every time the bent curve is at most as far from the diagonal as the straight chord, and
closer strictly inside. -/
lemma bend_lt_straightWidth {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    B.size * smoothingWidth (B.along u / B.size) < B.straightWidth (B.along u) := by
  obtain ⟨hα, hβ⟩ := h.len_pos
  have hη := h.size_pos
  set σ := B.along u with hσ
  have h1 : -B.len' < σ := by rw [hσ, along]; nlinarith [hu.2]
  have h2 : σ < B.len := by rw [hσ, along]; nlinarith [hu.1]
  rw [straightWidth, lt_div_iff₀ (by linarith)]
  rcases le_or_gt (B.size / 2) |σ| with hb | hb
  · rw [smoothingWidth_of_half_le_abs
        (by rw [abs_div, abs_of_pos hη, le_div_iff₀ hη]; linarith), abs_div,
      abs_of_pos hη, mul_div_cancel₀ _ hη.ne']
    rcases abs_cases σ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
  · have hle : B.size * smoothingWidth (σ / B.size) ≤ |σ| + B.size / 2 :=
      calc B.size * smoothingWidth (σ / B.size) ≤ B.size * (|σ / B.size| + 1 / 2) :=
            mul_le_mul_of_nonneg_left (smoothingWidth_le_abs_add _) hη.le
        _ = |σ| + B.size / 2 := by
            rw [abs_div, abs_of_pos hη, mul_add, mul_div_cancel₀ _ hη.ne']; ring
    obtain ⟨s1, s2⟩ := abs_lt.1 hb
    rcases le_total B.len' B.len with hab | hab <;>
      nlinarith [mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ B.len + B.len'),
        h.size_le, h.size_le', mul_pos hα hβ, abs_nonneg σ]

/-- Inside its time the curve stays in the triangle of the bend and its ends and misses the
centre: its coordinates along the two halves are not negative and not both zero. -/
lemma path_mem_sector {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ 0 < p + q ∧ B.path s u = B.centre + p • B.dir + q • B.dir' := by
  obtain ⟨hα, hβ⟩ := h.len_pos
  refine ⟨_, _, ?_, ?_, ?_, rfl⟩
  all_goals
    have hS : |B.along u| ≤ B.straightWidth (B.along u) := by
      rw [straightWidth, le_div_iff₀ (by linarith)]
      rcases abs_cases (B.along u) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e, along] <;>
        nlinarith [mul_nonneg (mul_nonneg hα.le (by linarith : 0 ≤ B.len + B.len'))
            (sub_nonneg.2 hu.2), mul_nonneg (mul_nonneg hβ.le (by linarith : 0 ≤ B.len + B.len'))
            hu.1]
    have hpos : 0 < B.straightWidth (B.along u) := by
      rw [straightWidth]
      refine div_pos ?_ (by linarith)
      rw [along]
      rcases le_total B.len' B.len with hab | hab <;>
        nlinarith [hu.1, hu.2, mul_pos hα hβ, mul_pos hα hα, mul_pos hβ hβ]
    have hb : |B.along u| ≤ B.size * smoothingWidth (B.along u / B.size) := by
      have := mul_le_mul_of_nonneg_left (abs_le_smoothingWidth (B.along u / B.size)) h.size_pos.le
      rwa [abs_div, abs_of_pos h.size_pos, mul_div_cancel₀ _ h.size_pos.ne'] at this
    have hb0 : 0 < B.size * smoothingWidth (B.along u / B.size) :=
      mul_pos h.size_pos (smoothingWidth_pos _)
    obtain ⟨a1, a2⟩ := abs_le.1 hb
    obtain ⟨b1, b2⟩ := abs_le.1 hS
    simp only [width]
  · nlinarith [hs.1, hs.2]
  · nlinarith [hs.1, hs.2]
  · rcases eq_or_lt_of_le hs.1 with e | e
    · rw [← e]; linarith
    · nlinarith [hs.2, mul_pos e hpos]

/-- Strictly inside its time the curve is inside the circle. -/
lemma norm_path_lt {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖B.path s u‖ < 3 / 4 := by
  obtain ⟨hα, hβ⟩ := h.len_pos
  set σ := B.along u with hσ
  set w := B.width s σ
  set p := (w + σ) / 2
  set q := (w - σ) / 2
  have e : B.path s u = (p / B.len) • B.start + (q / B.len') • B.finish +
      (1 - p / B.len - q / B.len') • B.centre := by
    simp only [path, start, finish, smul_add, smul_smul, div_mul_cancel₀ _ hα.ne',
      div_mul_cancel₀ _ hβ.ne']
    module
  obtain ⟨p', q', hp, hq, -, hpq⟩ := h.path_mem_sector hs (Ioo_subset_Icc_self hu)
  have hcoef : ∀ x y : ℝ, x • B.dir + y • B.dir' = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have h0 := congrArg (fun v : Plane => v 0) hxy
    have h1 := congrArg (fun v : Plane => v 1) hxy
    simp at h0 h1
    constructor <;> refine (mul_eq_zero.1 ?_).resolve_right h.indep <;> simp only [area]
    · linear_combination B.dir' 1 * h0 - B.dir' 0 * h1
    · linear_combination B.dir 0 * h1 - B.dir 1 * h0
  obtain ⟨ep, eq⟩ := hcoef (p - p') (q - q') (by
    have : B.centre + p • B.dir + q • B.dir' = B.centre + p' • B.dir + q' • B.dir' := hpq
    rw [← sub_eq_zero] at this
    rw [← this]
    module)
  rw [sub_eq_zero] at ep eq
  have hp0 : 0 ≤ p / B.len := div_nonneg (ep ▸ hp) hα.le
  have hq0 : 0 ≤ q / B.len' := div_nonneg (eq ▸ hq) hβ.le
  -- the share of the centre
  have hsum : 2 * (B.len * B.len') * (1 - p / B.len - q / B.len') =
      (B.len + B.len') * (B.straightWidth σ - w) := by
    simp only [p, q, straightWidth]
    field_simp
    ring
  rcases eq_or_lt_of_le hs.2 with hs1 | hs1
  · rw [hs1, h.path_one]
    have hD : B.start ≠ B.finish := fun he => by
      refine hα.ne' (hcoef B.len (-B.len') ?_).1
      rw [start, finish, add_right_inj] at he
      rw [he, neg_smul, add_neg_cancel]
    have h2 := norm_add_sq_real B.start (B.finish - B.start)
    rw [add_sub_cancel, h.norm_finish, h.norm_start] at h2
    have h3 := norm_add_sq_real B.start (u • (B.finish - B.start))
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hu.1.le, h.norm_start, mul_pow] at h3
    have hpos : 0 < ‖B.finish - B.start‖ := norm_pos_iff.2 (sub_ne_zero.2 hD.symm)
    by_contra hle
    have := pow_le_pow_left₀ (by norm_num) (not_lt.1 hle) 2
    have h4 : u * (3 / 4 : ℝ) ^ 2 = u * ((3 / 4) ^ 2 + 2 * ⟪B.start, B.finish - B.start⟫ +
        ‖B.finish - B.start‖ ^ 2) := congrArg (u * ·) h2
    nlinarith [mul_pos (mul_pos hu.1 (sub_pos.2 hu.2)) (pow_pos hpos 2)]
  · have hlt : w < B.straightWidth σ := by
      have := mul_lt_mul_of_pos_left (h.bend_lt_straightWidth hu) (sub_pos.2 hs1)
      simp only [w, width]
      rw [← hσ] at this
      linarith
    have hc : 0 < 1 - p / B.len - q / B.len' :=
      pos_of_mul_pos_right (hsum ▸ mul_pos (by linarith) (sub_pos.2 hlt)) (by positivity)
    rw [e]
    refine (norm_add₃_le).trans_lt ?_
    rw [norm_smul, norm_smul, norm_smul, h.norm_start, h.norm_finish, Real.norm_of_nonneg hp0,
      Real.norm_of_nonneg hq0, Real.norm_of_nonneg hc.le]
    nlinarith [mul_lt_mul_of_pos_left h.norm_centre hc]

/-- The velocity at the first end points into the disc. -/
lemma inner_startVel_neg {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ⟪B.start, B.startVel s⟫ < 0 := by
  obtain ⟨hα, hβ⟩ := h.len_pos
  have hc : ⟪B.start, B.centre - B.start⟫ < 0 := by
    have h2 := norm_add_sq_real B.start (B.centre - B.start)
    rw [add_sub_cancel, h.norm_start] at h2
    nlinarith [h.norm_centre, norm_nonneg B.centre, sq_nonneg ‖B.centre - B.start‖,
      mul_self_lt_mul_self (norm_nonneg B.centre) h.norm_centre]
  have hb : ⟪B.start, B.finish - B.start⟫ ≤ 0 := by
    have h2 := norm_add_sq_real B.start (B.finish - B.start)
    rw [add_sub_cancel, h.norm_finish, h.norm_start] at h2
    nlinarith [sq_nonneg ‖B.finish - B.start‖]
  have e : B.len • (-(B.len + B.len') • B.dir) = (B.len + B.len') • (B.centre - B.start) := by
    simp only [start]; module
  have hneg : ⟪B.start, -(B.len + B.len') • B.dir⟫ < 0 := by
    have := congrArg (fun v => ⟪B.start, v⟫) e
    simp only [real_inner_smul_right] at this ⊢
    nlinarith [mul_neg_of_pos_of_neg (by linarith : 0 < B.len + B.len') hc]
  have e2 : ⟪B.start, B.startVel s⟫ = (1 - s) * ⟪B.start, -(B.len + B.len') • B.dir⟫ +
      s * ⟪B.start, B.finish - B.start⟫ := by
    simp only [startVel, inner_add_right, real_inner_smul_right]
  rw [e2]
  rcases eq_or_lt_of_le hs.2 with e1 | e1
  · rw [e1]
    have hD : B.start ≠ B.finish := fun he => by
      rw [start, finish, add_right_inj] at he
      have h0 := congrArg (fun v : Plane => v 0) he
      have h1 := congrArg (fun v : Plane => v 1) he
      simp at h0 h1
      refine h.indep ?_
      simp only [area]
      refine (mul_eq_zero.1 ?_).resolve_left hα.ne'
      linear_combination B.dir' 1 * h0 - B.dir' 0 * h1
    have h2 := norm_add_sq_real B.start (B.finish - B.start)
    rw [add_sub_cancel, h.norm_finish, h.norm_start] at h2
    have : 0 < ‖B.finish - B.start‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hD.symm)) 2
    linarith
  · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 e1) hneg,
      mul_nonpos_of_nonneg_of_nonpos hs.1 hb]

/-- The velocity at the first end is not zero. -/
lemma startVel_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : B.startVel s ≠ 0 := fun he => by
  have := h.inner_startVel_neg hs
  rw [he, inner_zero_right] at this
  exact lt_irrefl 0 this

variable {n m : Plane} {δ ε s u : ℝ} (hn : ‖n‖ = 1) (ha : 0 < ⟪B.start, n⟫) (hδ : 0 < δ)
  (hs : s ∈ Icc (0 : ℝ) 1)

/-- A short turn leaves the first half before the middle of the bend. -/
lemma size_le_along {v : ℝ} (hv : v ≤ 0) : B.size / 2 ≤ B.along v := by
  have := h.size_le
  have := h.size_pos
  obtain ⟨hα, hβ⟩ := h.len_pos
  rw [along]; nlinarith

omit h in
/-- Between the turns the turned curve is the curve. -/
lemma turnedPath_eq_path (hδ : 0 < δ) (hε : 0 < ε) (h1 : -(δ / 3) ≤ u) (h2 : u ≤ 1 + ε / 3) :
    B.turnedPath n m δ ε s u = B.path s u := by
  rw [turnedPath, turnCutoff_of_ge (x := u / δ) (by rw [le_div_iff₀ hδ]; linarith),
    turnCutoff_of_ge (x := (1 - u) / ε) (by rw [le_div_iff₀ hε]; linarith)]
  module

include hn ha hs in
/-- Before its first end the turned curve is a rounded straight chord. -/
lemma exists_chordPath_eq :
    ∃ (e : Plane) (κ : ℝ), 0 < κ ∧ IsChordData B.start e n ((4 / 3 : ℝ) • e) ∧ ‖e - B.start‖ * κ =
        ‖B.startVel s‖ ∧
      ∀ ε, 0 < ε → ∀ v, (v ≤ 0 ∨ B.size / 2 ≤ B.along v) → v ≤ 1 + ε / 3 → κ * v ≤ 1 →
        B.turnedPath n m δ ε s v = chordPath B.start e n ((4 / 3 : ℝ) • e) (κ * δ) 1 (κ * v) := by
  set w := B.startVel s
  have hw : 0 < ‖w‖ := norm_pos_iff.2 (h.startVel_ne_zero hs)
  have hneg := h.inner_startVel_neg hs
  set κ := ‖w‖ ^ 2 / (-2 * ⟪B.start, w⟫)
  have hκ : 0 < κ := div_pos (pow_pos hw 2) (by linarith)
  set e := B.start + κ⁻¹ • w
  have hnorm : ‖e‖ = 3 / 4 := by
    have h2 := norm_add_sq_real B.start (κ⁻¹ • w)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hκ.le), h.norm_start]
      at h2
    have hz : 2 * (κ⁻¹ * ⟪B.start, w⟫) + (κ⁻¹ * ‖w‖) ^ 2 = 0 := by
      simp only [κ, inv_div]
      field_simp
      ring
    refine (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    linarith
  have hne : B.start ≠ e := fun he => h.startVel_ne_zero hs <| by
    have h0 : κ⁻¹ • w = 0 := add_left_cancel (a := B.start) (by rw [add_zero]; exact he.symm)
    exact (smul_eq_zero.1 h0).resolve_left (inv_ne_zero hκ.ne')
  have hout : (0 : ℝ) < ⟪e, (4 / 3 : ℝ) • e⟫ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]; norm_num
  refine ⟨e, κ, hκ, ?_, ?_, fun ε hε v hv hv1 hv2 => ?_⟩
  · exact ⟨hne, h.norm_start, hnorm, hn, by rw [norm_smul, hnorm]; norm_num, ha, hout⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hκ.le)]
    field_simp
  · have hal : B.size / 2 ≤ B.along v := hv.elim h.size_le_along id
    rw [chordPath_eq_left one_pos (by linarith), turnedPath, h.path_eq_start s hal,
      turnCutoff_of_ge (x := (1 - v) / ε) (by rw [le_div_iff₀ hε]; linarith),
      show κ * v / (κ * δ) = v / δ from mul_div_mul_left _ _ hκ.ne', add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hκ.le)]
    simp only [smul_neg, smul_smul]
    rw [show κ * v * (1 - turnCutoff (v / δ)) * (κ⁻¹ * ‖w‖) =
        v * (1 - turnCutoff (v / δ)) * ‖w‖ by field_simp,
      show κ * v * turnCutoff (v / δ) * κ⁻¹ = v * turnCutoff (v / δ) by field_simp]
    module

include hn ha hδ hs in
/-- Beyond the first turn the curve is the straight line in the outward direction. -/
lemma turnedPath_start (hε : 0 < ε) (hu : u ≤ -(2 * δ / 3)) :
    B.turnedPath n m δ ε s u = B.start + (-u * ‖B.startVel s‖) • n := by
  obtain ⟨e, κ, hκ, -, hspeed, heq⟩ := h.exists_chordPath_eq (m := m) (δ := δ) hn ha hs
  rw [heq ε hε u (.inl (by linarith)) (by linarith) (by nlinarith),
    chordPath_start (mul_pos hκ hδ) one_pos (by nlinarith), ← hspeed]
  congr 2
  ring

include hn ha hs in
/-- Before the first end the turned curve is outside the circle and near that end. -/
lemma norm_gt_of_neg (hε : 0 < ε) (hu : u < 0) :
    3 / 4 < ‖B.turnedPath n m δ ε s u‖ ∧
      ‖B.turnedPath n m δ ε s u - B.start‖ ≤ -u * ‖B.startVel s‖ := by
  obtain ⟨e, κ, hκ, hd, hspeed, heq⟩ := h.exists_chordPath_eq (m := m) (δ := δ) hn ha hs
  rw [heq ε hε u (.inl hu.le) (by linarith) (by nlinarith)]
  obtain ⟨h1, h2⟩ := hd.norm_gt_of_neg (δ := κ * δ) one_pos (mul_neg_of_pos_of_neg hκ hu)
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  rw [← hspeed]
  ring

include hn ha hδ hs in
/-- The turned curve is immersed up to the first end. -/
lemma deriv_turnedPath_ne_zero_left (hε : 0 < ε) (hu : u ≤ 0) :
    deriv (B.turnedPath n m δ ε s) u ≠ 0 := by
  obtain ⟨e, κ, hκ, hd, hspeed, heq⟩ := h.exists_chordPath_eq (m := m) (δ := δ) hn ha hs
  have hev : B.turnedPath n m δ ε s =ᶠ[𝓝 u]
      fun v => chordPath B.start e n ((4 / 3 : ℝ) • e) (κ * δ) 1 (κ * v) := by
    have h1 : ∀ᶠ v in 𝓝 u, B.size / 2 < B.len - (B.len + B.len') * v ∧ v < 1 ∧ κ * v < 1 := by
      refine (IsOpen.mem_nhds ?_ ?_)
      · exact (isOpen_lt (f := fun _ : ℝ => B.size / 2)
            (g := fun v => B.len - (B.len + B.len') * v) continuous_const (by fun_prop)).inter
          ((isOpen_lt continuous_id continuous_const).inter
            (isOpen_lt (f := fun v : ℝ => κ * v) (g := fun _ => 1) (by fun_prop) continuous_const))
      · obtain ⟨hα, hβ⟩ := h.len_pos
        refine ⟨?_, by linarith, by nlinarith⟩
        nlinarith [h.size_le]
    filter_upwards [h1] with v hv
    exact heq ε hε v (.inr hv.1.le) (by linarith [hv.2.1]) hv.2.2.le
  have hd' := hd.deriv_ne_zero (mul_pos hκ hδ) one_pos (κ * u)
  rw [hev.deriv_eq, deriv_comp_mul_left (f := chordPath B.start e n ((4 / 3 : ℝ) • e) (κ * δ) 1)]
  exact smul_ne_zero hκ.ne' hd'

include hn ha hs in
/-- Before the first end the turned curve does not meet itself. -/
lemma injOn_turnedPath_left (hε : 0 < ε) : InjOn (B.turnedPath n m δ ε s) (Icc (-δ) 0) := by
  obtain ⟨e, κ, hκ, hd, hspeed, heq⟩ := h.exists_chordPath_eq (m := m) (δ := δ) hn ha hs
  intro v hv v' hv' he
  rw [heq ε hε v (.inl hv.2) (by linarith [hv.2]) (by nlinarith [hv.2]),
    heq ε hε v' (.inl hv'.2) (by linarith [hv'.2]) (by nlinarith [hv'.2])] at he
  rw [chordPath_eq_left one_pos (by nlinarith [hv.2]),
    chordPath_eq_left one_pos (by nlinarith [hv'.2])] at he
  set c := turnCutoff (κ * v / (κ * δ))
  set c' := turnCutoff (κ * v' / (κ * δ))
  have := add_eq_zero_of_smul_add_smul hd.norm_turn hd.turn_ne_zero
    (α := κ * v * (1 - c) - κ * v' * (1 - c')) (β := κ * v * c - κ * v' * c') (by
      rw [← sub_eq_zero] at he
      rw [← he]
      module)
  exact mul_left_cancel₀ hκ.ne' (by linarith)

omit h in
/-- The velocity along the bend of a curve in the sector. -/
lemma hasDerivAt_path (s u : ℝ) : ∃ w, HasDerivAt (B.path s)
    (((w - (B.len + B.len')) / 2) • B.dir + ((w + (B.len + B.len')) / 2) • B.dir') u := by
  have hσ : HasDerivAt B.along (-(B.len + B.len')) u := by
    have := ((hasDerivAt_id u).const_mul (B.len + B.len')).const_sub B.len
    rwa [mul_one] at this
  have hw : DifferentiableAt ℝ (fun v => B.width s (B.along v)) u := by
    have := contDiff_smoothingWidth.differentiable (by simp)
    simp only [width, straightWidth, along]
    fun_prop
  refine ⟨deriv (fun v => B.width s (B.along v)) u,
    ((((hw.hasDerivAt.add hσ).div_const 2).smul_const B.dir).const_add B.centre).add
    (((hw.hasDerivAt.sub hσ).div_const 2).smul_const B.dir') |>.congr_deriv ?_⟩
  rw [sub_neg_eq_add, ← sub_eq_add_neg]

/-- The curve is immersed. -/
lemma deriv_path_ne_zero (s u : ℝ) : deriv (B.path s) u ≠ 0 := by
  obtain ⟨w, hw⟩ := hasDerivAt_path (B := B) s u
  rw [hw.deriv]
  intro h0
  have e0 := congrArg (fun v : Plane => v 0) h0
  have e1 := congrArg (fun v : Plane => v 1) h0
  simp at e0 e1
  obtain ⟨hα, hβ⟩ := h.len_pos
  refine h.indep ?_
  simp only [area]
  have : (B.len + B.len') * (B.dir 0 * B.dir' 1 - B.dir 1 * B.dir' 0) = 0 := by
    linear_combination (B.dir 0 + B.dir' 0) * e1 - (B.dir 1 + B.dir' 1) * e0
  exact (mul_eq_zero.1 this).resolve_left (by linarith)

/-- The curve does not meet itself. -/
lemma injective_path (s : ℝ) : Injective (B.path s) := by
  intro u v he
  obtain ⟨hα, hβ⟩ := h.len_pos
  have h0 := congrArg (fun w : Plane => w 0) he
  have h1 := congrArg (fun w : Plane => w 1) he
  simp [path] at h0 h1
  set wu := B.width s (B.along u)
  set wv := B.width s (B.along v)
  have e : (B.along u - B.along v) * (B.dir 0 * B.dir' 1 - B.dir 1 * B.dir' 0) = 0 := by
    linear_combination (B.dir 1 + B.dir' 1) * h0 - (B.dir 0 + B.dir' 0) * h1
  have := (mul_eq_zero.1 e).resolve_right h.indep
  simp only [along] at this
  exact mul_left_cancel₀ (by linarith : B.len + B.len' ≠ 0) (by linarith)

variable (hm : ‖m‖ = 1) (hb : 0 < ⟪B.finish, m⟫) (hε : 0 < ε)

include hn ha hδ hs hm hb hε

omit hn ha hε in
/-- After the last end the turned curve is outside the circle and near that end. -/
lemma norm_gt_of_one_lt (hu : 1 < u) :
    3 / 4 < ‖B.turnedPath n m δ ε s u‖ ∧
      ‖B.turnedPath n m δ ε s u - B.finish‖ ≤ (u - 1) * ‖B.reverse.startVel s‖ := by
  have := h.symm.norm_gt_of_neg (m := n) (δ := ε) hm hb hs hδ (show 1 - u < 0 by linarith)
  rw [turnedPath_reverse, neg_sub] at this
  exact this

/-- The turned curve is immersed. -/
lemma deriv_turnedPath_ne_zero (u : ℝ) : deriv (B.turnedPath n m δ ε s) u ≠ 0 := by
  rcases le_or_gt u 0 with hu | hu
  · exact h.deriv_turnedPath_ne_zero_left hn ha hδ hs hε hu
  rcases le_or_gt 1 u with hu' | hu'
  · have e : B.turnedPath n m δ ε s = fun v => B.reverse.turnedPath m n ε δ s (1 - v) :=
      funext fun v => (turnedPath_reverse n m δ ε s v).symm
    rw [e, deriv_comp_const_sub (f := B.reverse.turnedPath m n ε δ s), neg_ne_zero]
    exact h.symm.deriv_turnedPath_ne_zero_left hm hb hε hs hδ (by linarith)
  · have e : B.turnedPath n m δ ε s =ᶠ[𝓝 u] B.path s := by
      filter_upwards [Ioo_mem_nhds hu hu'] with v hv
      exact turnedPath_eq_path hδ hε (by linarith [hv.1]) (by linarith [hv.2])
    rw [e.deriv_eq]
    exact h.deriv_path_ne_zero s u

omit hn ha hm hb in
/-- Within the unit interval the turned curve is inside the closed disc. -/
lemma norm_turnedPath_le (hu : u ∈ Icc (0 : ℝ) 1) : ‖B.turnedPath n m δ ε s u‖ ≤ 3 / 4 := by
  rw [turnedPath_eq_path hδ hε (by linarith [hu.1]) (by linarith [hu.2])]
  rcases eq_or_lt_of_le hu.1 with e | e
  · rw [← e, h.path_eq_start s (h.size_le_along le_rfl), zero_smul, add_zero, h.norm_start]
  rcases eq_or_lt_of_le hu.2 with e' | e'
  · rw [e', ← path_reverse, sub_self, h.symm.path_eq_start s (h.symm.size_le_along le_rfl),
      zero_smul, add_zero, h.symm.norm_start]
  exact (h.norm_path_lt hs ⟨e, e'⟩).le

/-- The turned curve does not meet itself when the turns are short. -/
lemma injOn_turnedPath
    (hfar : δ * ‖B.startVel s‖ + ε * ‖B.reverse.startVel s‖ < ‖B.finish - B.start‖) :
    InjOn (B.turnedPath n m δ ε s) (Icc (-δ) (1 + ε)) := by
  intro u hu v hv he
  wlog huv : u ≤ v generalizing u v
  · exact (this hv hu he.symm (le_of_not_ge huv)).symm
  by_cases hu0 : u < 0
  · have hgt := h.norm_gt_of_neg (m := m) (δ := δ) hn ha hs hε hu0
    rcases lt_or_ge v 0 with hv0 | hv0
    · exact h.injOn_turnedPath_left hn ha hs hε ⟨hu.1, hu0.le⟩ ⟨hv.1, hv0.le⟩ he
    rcases le_or_gt v 1 with hv1 | hv1
    · have := h.norm_turnedPath_le (n := n) (m := m) hδ hs hε ⟨hv0, hv1⟩
      rw [← he] at this
      linarith [hgt.1]
    · exfalso
      have h1 := hgt.2
      have h2 := (h.norm_gt_of_one_lt hδ hs hm hb (n := n) (ε := ε) hv1).2
      rw [← he] at h2
      have h3 := norm_sub_le_norm_sub_add_norm_sub B.finish (B.turnedPath n m δ ε s u) B.start
      rw [norm_sub_rev B.finish (B.turnedPath n m δ ε s u)] at h3
      nlinarith [hu.1, hv.2, norm_nonneg (B.startVel s), norm_nonneg (B.reverse.startVel s)]
  rcases le_or_gt v 1 with hv1 | hv1
  · rw [turnedPath_eq_path hδ hε (by linarith) (by linarith),
      turnedPath_eq_path hδ hε (by linarith) (by linarith)] at he
    exact h.injective_path s he
  have hgt := h.norm_gt_of_one_lt hδ hs hm hb (n := n) (ε := ε) hv1
  rcases le_or_gt u 1 with hu1 | hu1
  · have := h.norm_turnedPath_le (n := n) (m := m) hδ hs hε ⟨not_lt.1 hu0, hu1⟩
    rw [he] at this
    linarith [hgt.1]
  · have := h.symm.injOn_turnedPath_left (m := n) (δ := ε) hm hb hs hδ
      (show 1 - u ∈ Icc (-ε) 0 from ⟨by linarith [hu.2], by linarith⟩)
      (show 1 - v ∈ Icc (-ε) 0 from ⟨by linarith [hv.2], by linarith⟩)
      (by rw [turnedPath_reverse, turnedPath_reverse]; exact he)
    linarith

end IsValid

/-- The turned curve depends smoothly on a parameter that moves the stage within the unit
interval, the turning times, and the time. -/
lemma IsValid.contDiff_turnedPath (h : B.IsValid) (n m : Plane) {stage δ ε : ℝ → ℝ}
    (hst : ∀ s, stage s ∈ Icc (0 : ℝ) 1) (hstage : ContDiff ℝ ∞ stage) (hδ : ContDiff ℝ ∞ δ)
    (hε : ContDiff ℝ ∞ ε) (hδ0 : ∀ s, δ s ≠ 0) (hε0 : ∀ s, ε s ≠ 0) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => B.turnedPath n m (δ p.1) (ε p.1) (stage p.1) p.2 := by
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => B.path (stage p.1) p.2 := by
    have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothingWidth
        ((B.len - (B.len + B.len') * p.2) / B.size) :=
      contDiff_smoothingWidth.comp (by fun_prop)
    simp only [path, width, straightWidth, along]
    fun_prop
  have hv : ∀ C : Bend, ContDiff ℝ ∞ fun p : ℝ × ℝ => C.startVel (stage p.1) := fun C => by
    simp only [startVel]; fun_prop
  have hn₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ‖B.startVel (stage p.1)‖ :=
    (hv B).norm ℝ fun p => h.startVel_ne_zero (hst p.1)
  have hn₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ‖B.reverse.startVel (stage p.1)‖ :=
    (hv B.reverse).norm ℝ fun p => h.symm.startVel_ne_zero (hst p.1)
  have hc₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnCutoff (p.2 / δ p.1) :=
    smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_snd.div (hδ.comp contDiff_fst) fun p => hδ0 _)).add
        contDiff_const)
  have hc₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnCutoff ((1 - p.2) / ε p.1) :=
    smoothTransition.contDiff.comp
      ((contDiff_const.mul ((contDiff_const.sub contDiff_snd).div (hε.comp contDiff_fst)
        fun p => hε0 _)).add contDiff_const)
  exact (hw.add ((contDiff_snd.mul (contDiff_const.sub hc₁)).smul
    ((hn₁.smul contDiff_const).neg.sub (hv B)))).add
    (((contDiff_snd.sub contDiff_const).mul (contDiff_const.sub hc₂)).smul
      ((hn₂.smul contDiff_const).add (hv B.reverse)))

end Bend

end Canon.Skein.BandModel
