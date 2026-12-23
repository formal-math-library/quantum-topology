import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.PortLayoutFacts

/-!
# Where the frame of a sheet lies

The arcs of the low and the high strands in a sheet and the squares above and below all ports:
the sides on which they are, and their mutual positions with one another and, near the ports, with
the pieces of the bands.

## Main definitions

* `Canon.Skein.ProbeLayout.bandPoint`: a point of an arc near its port in the coordinates of the
  band.

## Main statements

* `Canon.Skein.ProbeLayout.lowArc_side`, `highArc_side`: low arcs are on the upper side or near
  their ports at the left, high arcs on the lower side or near their ports at the right.
* `Canon.Skein.ProbeLayout.lowArc_ne_lowArc` and the other statements of the form `_ne_`: the
  pieces are apart.
-/

noncomputable section

open Set

namespace Canon.Skein.ProbeLayout

open RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {n : ℕ} (i : Fin n) (s : Bool)

/-- A port is below the number of ports. -/
lemma port_succ_le (i : Fin n) : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt

/-- The heights and the end of the arc of a low strand. -/
theorem lowArc_data (x : κ) : (lowArc i s x).lo = (i : ℕ) + (bif s then 4 / 64 else -5 / 64) ∧
    (lowArc i s x).hi = n + 2 ∧ (lowArc i s x).tip = (x, s) ∧ ∀ t, (lowArc i s x).w t = 0 := by
  cases s
  · simp [lowArc, StepStrand.tip]
    ring_nf
  · simp [lowArc, StepStrand.tip]

/-- The heights and the end of the arc of a high strand. -/
theorem highArc_data (y : κ) : (highArc i s y).lo = -2 ∧
    (highArc i s y).hi = (i : ℕ) + (bif s then 5 / 64 else -4 / 64) ∧
    (highArc i s y).tip = (y, s) ∧ ∀ t, (highArc i s y).w t = 0 := by
  cases s
  · simp [highArc, StepStrand.tip]
    ring_nf
  · simp [highArc, StepStrand.tip]

/-- The places of the arc of a low strand: up to the ports' top it is left of its port, beyond
its turn at the far left. -/
theorem lowArc_x (x : κ) (t : ℝ) :
    (lowArc i s x).x t ∈ Icc (((i : ℕ) : ℝ) - 10 * unit) (i : ℕ) ∧
      (t ≤ n + 1 → (lowArc i s x).x t ≤ (i : ℕ) - (bif s then 2 * unit else 3 * unit)) ∧
      ((i : ℕ) + (bif s then 8 / 64 else -1 / 64) ≤ t → t ≤ n + 1 →
        (lowArc i s x).x t = (i : ℕ) - 10 * unit) ∧
      (n + 3 / 2 ≤ t → (lowArc i s x).x t = (i : ℕ)) ∧
      (t ≤ (i : ℕ) + (bif s then 9 / 128 else -9 / 128) →
        (lowArc i s x).x t = (i : ℕ) - (bif s then 2 * unit else 3 * unit)) := by
  have hi := port_succ_le i
  have hu := unit_pos
  have h' : ((n : ℝ) + 1) < n + 3 / 2 := by linarith
  obtain ⟨h3, h4⟩ := heightRamp_mem ((n : ℝ) + 1) (n + 3 / 2) t
  cases s
  · have h : ((i : ℕ) : ℝ) - 9 / 128 < (i : ℕ) - 1 / 64 := by linarith
    obtain ⟨h1, h2⟩ := heightRamp_mem (((i : ℕ) : ℝ) - 9 / 128) ((i : ℕ) - 1 / 64) t
    simp only [lowArc, twoRamps, cond_false, mem_Icc]
    refine ⟨⟨by nlinarith, ?_⟩, fun h5 => ?_, fun h5 h6 => ?_, fun h5 => ?_, fun h5 => ?_⟩
    · rcases le_or_gt t (n + 1) with h5 | h5
      · rw [heightRamp_of_le h' h5]; nlinarith
      · rw [heightRamp_of_ge h (by linarith)]; nlinarith
    · rw [heightRamp_of_le h' h5]; nlinarith
    · rw [heightRamp_of_le h' h6, heightRamp_of_ge h (by linarith)]; ring
    · rw [heightRamp_of_ge h' h5, heightRamp_of_ge h (by linarith)]; ring
    · rw [heightRamp_of_le h' (by linarith), heightRamp_of_le h (by linarith)]; ring
  · have h : ((i : ℕ) : ℝ) + 9 / 128 < (i : ℕ) + 8 / 64 := by linarith
    obtain ⟨h1, h2⟩ := heightRamp_mem (((i : ℕ) : ℝ) + 9 / 128) ((i : ℕ) + 8 / 64) t
    simp only [lowArc, twoRamps, cond_true, mem_Icc]
    refine ⟨⟨by nlinarith, ?_⟩, fun h5 => ?_, fun h5 h6 => ?_, fun h5 => ?_, fun h5 => ?_⟩
    · rcases le_or_gt t (n + 1) with h5 | h5
      · rw [heightRamp_of_le h' h5]; nlinarith
      · rw [heightRamp_of_ge h (by linarith)]; nlinarith
    · rw [heightRamp_of_le h' h5]; nlinarith
    · rw [heightRamp_of_le h' h6, heightRamp_of_ge h (by linarith)]; ring
    · rw [heightRamp_of_ge h' h5, heightRamp_of_ge h (by linarith)]; ring
    · rw [heightRamp_of_le h' (by linarith), heightRamp_of_le h h5]; ring

/-- The places of the arc of a high strand: above the ports' bottom it is right of its port,
before its turn at the far right. -/
theorem highArc_x (y : κ) (t : ℝ) :
    (highArc i s y).x t ∈ Icc ((i : ℕ) : ℝ) ((i : ℕ) + 10 * unit) ∧
      (-3 / 2 ≤ t → (i : ℕ) + (bif s then 3 * unit else 2 * unit) ≤ (highArc i s y).x t) ∧
      (-3 / 2 ≤ t → t ≤ (i : ℕ) + (bif s then 1 / 64 else -7 / 64) →
        (highArc i s y).x t = (i : ℕ) + 10 * unit) ∧
      (t ≤ -19 / 10 → (highArc i s y).x t = (i : ℕ)) ∧
      ((i : ℕ) + (bif s then 9 / 128 else -9 / 128) ≤ t →
        (highArc i s y).x t = (i : ℕ) + (bif s then 3 * unit else 2 * unit)) := by
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hu := unit_pos
  have h' : (-19 / 10 : ℝ) < -3 / 2 := by norm_num
  obtain ⟨h3, h4⟩ := heightRamp_mem (-19 / 10 : ℝ) (-3 / 2) t
  cases s
  · have h : ((i : ℕ) : ℝ) - 7 / 64 < (i : ℕ) - 9 / 128 := by linarith
    obtain ⟨h1, h2⟩ := heightRamp_mem (((i : ℕ) : ℝ) - 7 / 64) ((i : ℕ) - 9 / 128) t
    simp only [highArc, twoRamps, cond_false, mem_Icc]
    refine ⟨⟨?_, by nlinarith⟩, fun h5 => ?_, fun h5 h6 => ?_, fun h5 => ?_, fun h5 => ?_⟩
    · rcases le_or_gt (-3 / 2) t with h5 | h5
      · rw [heightRamp_of_ge h' h5]; nlinarith
      · rw [heightRamp_of_le h (by linarith)]; nlinarith
    · rw [heightRamp_of_ge h' h5]; nlinarith
    · rw [heightRamp_of_ge h' h5, heightRamp_of_le h (by linarith)]; ring
    · rw [heightRamp_of_le h' h5, heightRamp_of_le h (by linarith)]; ring
    · rw [heightRamp_of_ge h' (by linarith), heightRamp_of_ge h (by linarith)]; ring
  · have h : ((i : ℕ) : ℝ) + 1 / 64 < (i : ℕ) + 9 / 128 := by linarith
    obtain ⟨h1, h2⟩ := heightRamp_mem (((i : ℕ) : ℝ) + 1 / 64) ((i : ℕ) + 9 / 128) t
    simp only [highArc, twoRamps, cond_true, mem_Icc]
    refine ⟨⟨?_, by nlinarith⟩, fun h5 => ?_, fun h5 h6 => ?_, fun h5 => ?_, fun h5 => ?_⟩
    · rcases le_or_gt (-3 / 2) t with h5 | h5
      · rw [heightRamp_of_ge h' h5]; nlinarith
      · rw [heightRamp_of_le h (by linarith)]; nlinarith
    · rw [heightRamp_of_ge h' h5]; nlinarith
    · rw [heightRamp_of_ge h' h5, heightRamp_of_le h h6]; ring
    · rw [heightRamp_of_le h' h5, heightRamp_of_le h (by linarith)]; ring
    · rw [heightRamp_of_ge h' (by linarith), heightRamp_of_ge h h5]; ring

/-- A point of the arc of a low strand is on the upper side or near the port, at its left. -/
theorem lowArc_side (x : κ) {t : ℝ} (ht : t ∈ Icc (lowArc i s x).lo (lowArc i s x).hi) :
    (lowArc i s x).point t ∈ upperSide n ∨ |(lowArc i s x).x t - (i : ℕ)| ≤ 1 / 8 ∧
      (lowArc i s x).x t ≤ (i : ℕ) ∧ |t - (i : ℕ)| ≤ 1 / 5 ∧ (lowArc i s x).w t = 0 := by
  obtain ⟨hlo, -, -, hw⟩ := lowArc_data i s x
  obtain ⟨⟨h1, h2⟩, -, h3, -⟩ := lowArc_x i s x t
  rw [hlo] at ht
  have hu : unit = 1 / 128 := rfl
  rcases le_or_gt t ((i : ℕ) + 1 / 5) with h | h
  · refine .inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, h2, abs_le.2 ⟨?_, by linarith⟩, hw t⟩
    cases s <;> simp at ht <;> linarith [ht.1]
  · refine .inl ⟨hw t, ?_⟩
    rcases le_or_gt ((n : ℝ) + 1) t with h' | h'
    · exact .inl h'
    · refine .inr ⟨i, ?_⟩
      have := h3 (by cases s <;> simp <;> linarith) h'.le
      simp only [StepStrand.point_apply_zero, StepStrand.point_apply_one, this, hu]
      norm_num
      linarith

/-- A point of the arc of a high strand is on the lower side or near the port, at its right. -/
theorem highArc_side (y : κ) {t : ℝ} (ht : t ∈ Icc (highArc i s y).lo (highArc i s y).hi) :
    (highArc i s y).point t ∈ lowerSide n ∨ |(highArc i s y).x t - (i : ℕ)| ≤ 1 / 8 ∧
      ((i : ℕ) : ℝ) < (highArc i s y).x t ∧ |t - (i : ℕ)| ≤ 1 / 5 ∧ (highArc i s y).w t = 0 := by
  obtain ⟨-, hhi, -, hw⟩ := highArc_data i s y
  obtain ⟨⟨h1, h2⟩, h6, h3, -⟩ := highArc_x i s y t
  rw [hhi] at ht
  have hu : unit = 1 / 128 := rfl
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  rcases le_or_gt (((i : ℕ) : ℝ) - 1 / 5) t with h | h
  · refine .inr ⟨abs_le.2 ⟨by linarith, by linarith⟩, ?_, abs_le.2 ⟨by linarith, ?_⟩, hw t⟩
    · have := h6 (by linarith)
      cases s <;> simp at this <;> linarith
    · cases s <;> simp at ht <;> linarith [ht.2]
  · refine .inl ⟨hw t, ?_⟩
    rcases le_or_gt t (-1) with h' | h'
    · exact .inl h'
    · refine .inr ⟨i, ?_⟩
      have := h3 (by linarith) (by cases s <;> simp <;> linarith)
      simp only [StepStrand.point_apply_zero, StepStrand.point_apply_one, this, hu]
      norm_num
      linarith

/-- The square above all ports is on the upper side. -/
theorem lowSquare_side (n : ℕ) (a : CouponLabel κ Coupon) (p : Icc (0 : ℝ × ℝ) 1) :
    (lowSquare n a).map p ∈ upperSide n := by
  obtain ⟨-, ⟨h, -⟩, h2⟩ := (lowSquare n a).map_mem p
  rw [show (lowSquare n a).corner 1 = (n : ℝ) + 2 by simp [lowSquare, rectangle]] at h
  exact ⟨h2.trans (by simp [lowSquare, rectangle]), .inl (by linarith)⟩

/-- The square below all ports is on the lower side. -/
theorem highSquare_side (n : ℕ) (a : CouponLabel κ Coupon) (p : Icc (0 : ℝ × ℝ) 1) :
    (highSquare n a).map p ∈ lowerSide n := by
  obtain ⟨-, ⟨-, h⟩, h2⟩ := (highSquare n a).map_mem p
  rw [show (highSquare n a).corner 1 + (highSquare n a).height = -2 by
    simp [highSquare, rectangle]] at h
  exact ⟨h2.trans (by simp [highSquare, rectangle]), .inl (by linarith)⟩

/-- Places within an eighth of two different ports differ. -/
lemma port_eq_of_near {i j : Fin n} {X : ℝ} (hi : |X - (i : ℕ)| ≤ 1 / 8)
    (hj : |X - (j : ℕ)| ≤ 1 / 8) : i = j := by
  rw [abs_le] at hi hj
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h <;>
    have : ((_ : ℕ) : ℝ) + 1 ≤ (_ : ℕ) := (by exact_mod_cast h) <;> linarith

/-- Arcs of low strands of different ports are apart. -/
theorem lowArc_ne_lowArc {j : Fin n} (h : i ≠ j) (s' : Bool) (x x' : κ) (t t' : ℝ) :
    (lowArc i s x).point t ≠ (lowArc j s' x').point t' := by
  intro he
  have hx : (lowArc i s x).x t = (lowArc j s' x').x t' := congrArg (fun p : Space => p 0) he
  obtain ⟨⟨h1, h2⟩, -⟩ := lowArc_x i s x t
  obtain ⟨⟨h3, h4⟩, -⟩ := lowArc_x j s' x' t'
  have hu : unit = 1 / 128 := rfl
  exact h (port_eq_of_near (X := (lowArc i s x).x t) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩))

/-- Arcs of high strands of different ports are apart. -/
theorem highArc_ne_highArc {j : Fin n} (h : i ≠ j) (s' : Bool) (y y' : κ) (t t' : ℝ) :
    (highArc i s y).point t ≠ (highArc j s' y').point t' := by
  intro he
  have hx : (highArc i s y).x t = (highArc j s' y').x t' := congrArg (fun p : Space => p 0) he
  obtain ⟨⟨h1, h2⟩, -⟩ := highArc_x i s y t
  obtain ⟨⟨h3, h4⟩, -⟩ := highArc_x j s' y' t'
  have hu : unit = 1 / 128 := rfl
  exact h (port_eq_of_near (X := (highArc i s y).x t) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩))

/-- The arcs of low and of high strands are apart. -/
theorem lowArc_ne_highArc (j : Fin n) (s' : Bool) (x y : κ) {t t' : ℝ}
    (ht : t ∈ Icc (lowArc i s x).lo (lowArc i s x).hi)
    (ht' : t' ∈ Icc (highArc j s' y).lo (highArc j s' y).hi) :
    (lowArc i s x).point t ≠ (highArc j s' y).point t' := by
  intro he
  obtain rfl : t = t' := congrArg (fun p : Space => p 1) he
  have hx : (lowArc i s x).x t = (highArc j s' y).x t := congrArg (fun p : Space => p 0) he
  obtain ⟨⟨h1, h2⟩, h5, -⟩ := lowArc_x i s x t
  obtain ⟨⟨h3, h4⟩, -⟩ := highArc_x j s' y t
  have hu : unit = 1 / 128 := rfl
  obtain rfl := port_eq_of_near (i := i) (j := j) (X := (lowArc i s x).x t)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [(highArc_data i s' y).2.1] at ht'
  have hn := port_succ_le i
  have := h5 (by cases s' <;> simp at ht' <;> linarith [ht'.2])
  cases s <;> simp at this <;> linarith

/-- The inside of the arc of a low strand misses the squares above and below all ports. -/
theorem lowArc_ne_frame (x : κ) (a : CouponLabel κ Coupon) {t : ℝ}
    (ht : t ∈ Ioo (lowArc i s x).lo (lowArc i s x).hi) (p : Icc (0 : ℝ × ℝ) 1) :
    (lowArc i s x).point t ≠ (lowSquare n a).map p ∧
      (lowArc i s x).point t ≠ (highSquare n a).map p := by
  obtain ⟨hlo, hhi, -⟩ := lowArc_data i s x
  rw [hlo, hhi] at ht
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  constructor <;> intro he <;> have := congrArg (fun z : Space => z 1) he
  · obtain ⟨-, ⟨h, -⟩, -⟩ := (lowSquare n a).map_mem p
    simp [lowSquare, rectangle] at this h
    linarith [ht.2]
  · obtain ⟨-, ⟨-, h⟩, -⟩ := (highSquare n a).map_mem p
    simp [highSquare, rectangle] at this h
    cases s <;> simp at ht <;> linarith [ht.1]

/-- The inside of the arc of a high strand misses the squares above and below all ports. -/
theorem highArc_ne_frame (y : κ) (a : CouponLabel κ Coupon) {t : ℝ}
    (ht : t ∈ Ioo (highArc i s y).lo (highArc i s y).hi) (p : Icc (0 : ℝ × ℝ) 1) :
    (highArc i s y).point t ≠ (lowSquare n a).map p ∧
      (highArc i s y).point t ≠ (highSquare n a).map p := by
  obtain ⟨hlo, hhi, -⟩ := highArc_data i s y
  rw [hlo, hhi] at ht
  have hi := port_succ_le i
  constructor <;> intro he <;> have := congrArg (fun z : Space => z 1) he
  · obtain ⟨-, ⟨h, -⟩, -⟩ := (lowSquare n a).map_mem p
    simp [lowSquare, rectangle] at this h
    cases s <;> simp at ht <;> linarith [ht.2]
  · obtain ⟨-, ⟨-, h⟩, -⟩ := (highSquare n a).map_mem p
    simp [highSquare, rectangle] at this h
    linarith [ht.1]

/-- The squares above and below all ports are apart. -/
theorem lowSquare_ne_highSquare (n : ℕ) (a a' : CouponLabel κ Coupon)
    (p q : Icc (0 : ℝ × ℝ) 1) : (lowSquare n a).map p ≠ (highSquare n a').map q := by
  intro he
  obtain ⟨-, ⟨h, -⟩, -⟩ := (lowSquare n a).map_mem p
  obtain ⟨-, ⟨-, k⟩, -⟩ := (highSquare n a').map_mem q
  have := congrArg (fun z : Space => z 1) he
  simp [lowSquare, highSquare, rectangle] at this h k
  linarith [Nat.cast_nonneg (α := ℝ) n]

section Band

/-- A point of an arc near the port `i` of an end with flag `s`, in the coordinates of the band. -/
def bandPoint (S : StepStrand κ) (i : ℕ) (s : Bool) (t : ℝ) : Space :=
  !₂[S.x t - i, portLevel s + (t - i), 0]

variable {x y w : κ}

/-- Near its port an arc of a low strand misses the strands of the band with the loop. -/
theorem lowArc_ne_loopStrand (x' x y w : κ) (j : Fin 9) {t t' : ℝ}
    (ht : t ∈ Icc (lowArc i s x').lo (lowArc i s x').hi) (hz : |t - (i : ℕ)| ≤ 1 / 5)
    (ht' : t' ∈ Icc (loopStrand x y w j).lo (loopStrand x y w j).hi) :
    bandPoint (lowArc i s x') i s t ≠ (loopStrand x y w j).point t' := by
  intro he
  obtain rfl : portLevel s + (t - (i : ℕ)) = t' := congrArg (fun p : Space => p 1) he
  have hx : (lowArc i s x').x t - (i : ℕ) = (loopStrand x y w j).x _ :=
    congrArg (fun p : Space => p 0) he
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := lowArc_x i s x' t
  have := port_succ_le i
  have h4 := h3 (by linarith [(abs_le.1 hz).2])
  rw [(lowArc_data i s x').1] at ht
  simp only [loopStrand_lo, loopStrand_hi, mem_Icc] at ht'
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hu := unit_pos
  by_cases h6 : j = 6
  · subst h6
    cases s <;> simp [portLevel] at ht' <;> linarith
  by_cases h7 : j = 7
  · subst h7
    cases s <;> simp [portLevel] at ht' <;> linarith
  rw [(loopStrand_straight x y w h6 h7 _).1] at hx
  fin_cases j <;> cases s <;> simp [portLevel] at hx ht ht' h4 h6 h7 <;> linarith [ht.1]

/-- Near its port an arc of a high strand misses the strands of the band with the loop. -/
theorem highArc_ne_loopStrand (y' x y w : κ) (j : Fin 9) {t t' : ℝ}
    (ht : t ∈ Icc (highArc i s y').lo (highArc i s y').hi) (hz : |t - (i : ℕ)| ≤ 1 / 5)
    (ht' : t' ∈ Icc (loopStrand x y w j).lo (loopStrand x y w j).hi) :
    bandPoint (highArc i s y') i s t ≠ (loopStrand x y w j).point t' := by
  intro he
  obtain rfl : portLevel s + (t - (i : ℕ)) = t' := congrArg (fun p : Space => p 1) he
  have hx : (highArc i s y').x t - (i : ℕ) = (loopStrand x y w j).x _ :=
    congrArg (fun p : Space => p 0) he
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := highArc_x i s y' t
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have h4 := h3 (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])
  rw [(highArc_data i s y').2.1] at ht
  simp only [loopStrand_lo, loopStrand_hi, mem_Icc] at ht'
  have hu := unit_pos
  by_cases h6 : j = 6
  · subst h6
    cases s <;> simp [portLevel] at ht' <;> linarith
  by_cases h7 : j = 7
  · subst h7
    cases s <;> simp [portLevel] at ht' <;> linarith
  rw [(loopStrand_straight x y w h6 h7 _).1] at hx
  fin_cases j <;> cases s <;> simp [portLevel] at hx ht ht' h4 h6 h7 <;> linarith [ht.2]

/-- Near its port an arc of a low strand misses the strands of a cut band. -/
theorem lowArc_ne_cutStrand (x' x y : κ) (s' : Bool) (k : Fin 2) {t t' : ℝ}
    (ht : t ∈ Icc (lowArc i s x').lo (lowArc i s x').hi) (hz : |t - (i : ℕ)| ≤ 1 / 5)
    (ht' : t' ∈ Icc (cutStrand s' 0 (portLevel s') x y k).lo
      (cutStrand s' 0 (portLevel s') x y k).hi) :
    bandPoint (lowArc i s x') i s t ≠ (cutStrand s' 0 (portLevel s') x y k).point t' := by
  intro he
  obtain rfl : portLevel s + (t - (i : ℕ)) = t' := congrArg (fun p : Space => p 1) he
  obtain ⟨⟨e1, e2⟩, -, e3⟩ := cutStrand_data s' 0 (portLevel s') x y k
  have hx : (lowArc i s x').x t - (i : ℕ) = (cutStrand s' 0 (portLevel s') x y k).x _ :=
    congrArg (fun p : Space => p 0) he
  rw [(e3 _).1] at hx
  rw [(lowArc_data i s x').1] at ht
  rw [e1, e2] at ht'
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have := port_succ_le i
  have h4 := (lowArc_x i s x' t).2.1 (by linarith)
  have hu := unit_pos
  fin_cases k <;> cases s <;> cases s' <;> simp [portLevel] at hx ht ht' h4 <;>
    linarith [ht.1, ht'.1, ht'.2]

/-- Near its port an arc of a high strand misses the strands of a cut band. -/
theorem highArc_ne_cutStrand (y' x y : κ) (s' : Bool) (k : Fin 2) {t t' : ℝ}
    (ht : t ∈ Icc (highArc i s y').lo (highArc i s y').hi) (hz : |t - (i : ℕ)| ≤ 1 / 5)
    (ht' : t' ∈ Icc (cutStrand s' 0 (portLevel s') x y k).lo
      (cutStrand s' 0 (portLevel s') x y k).hi) :
    bandPoint (highArc i s y') i s t ≠ (cutStrand s' 0 (portLevel s') x y k).point t' := by
  intro he
  obtain rfl : portLevel s + (t - (i : ℕ)) = t' := congrArg (fun p : Space => p 1) he
  obtain ⟨⟨e1, e2⟩, -, e3⟩ := cutStrand_data s' 0 (portLevel s') x y k
  have hx : (highArc i s y').x t - (i : ℕ) = (cutStrand s' 0 (portLevel s') x y k).x _ :=
    congrArg (fun p : Space => p 0) he
  rw [(e3 _).1] at hx
  rw [(highArc_data i s y').2.1] at ht
  rw [e1, e2] at ht'
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have h4 := (highArc_x i s y' t).2.1 (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])
  have hu := unit_pos
  fin_cases k <;> cases s <;> cases s' <;> simp [portLevel] at hx ht ht' h4 <;>
    linarith [ht.2, ht'.1, ht'.2]

/-- Near its port the inside of an arc of a low strand misses the squares of the band. -/
theorem lowArc_ne_bandSquare (x' : κ) (B : BandBoxes Coupon x y w) (j : Fin 7) (s' : Bool)
    (k : Fin 3) (a : CouponLabel κ Coupon) {t : ℝ}
    (ht : t ∈ Ioo (lowArc i s x').lo (lowArc i s x').hi) (hz : |t - (i : ℕ)| ≤ 1 / 5)
    (p : Icc (0 : ℝ × ℝ) 1) :
    bandPoint (lowArc i s x') i s t ≠ (loopSquare B j).map p ∧
      bandPoint (lowArc i s x') i s t ≠ (portSquare s' 0 (portLevel s') k a).map p := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  constructor <;> intro he
  · obtain ⟨-, ⟨h3, h4⟩, -⟩ := loopSquare_mem x y w B j p
    rw [← he] at h3 h4
    fin_cases j <;> cases s <;> simp [portLevel, bandPoint] at h3 h4 <;> linarith
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := portSquare_mem s' 0 (portLevel s') k a p
    rw [← he] at h1 h2 h3 h4
    rw [(lowArc_data i s x').1] at ht
    have := port_succ_le i
    have h5 := (lowArc_x i s x' t).2.1 (by linarith)
    have h6 := (lowArc_x i s x' t).2.2.1
    have hu := unit_pos
    fin_cases k <;> cases s <;> cases s' <;>
      simp [portLevel, bandPoint] at h1 h2 h3 h4 ht h5 h6 <;>
      first
        | linarith [ht.1]
        | linarith [ht.1, h6 (by linarith) (by linarith)]

/-- Near its port the inside of an arc of a high strand misses the squares of the band. -/
theorem highArc_ne_bandSquare (y' : κ) (B : BandBoxes Coupon x y w) (j : Fin 7) (s' : Bool)
    (k : Fin 3) (a : CouponLabel κ Coupon) {t : ℝ}
    (ht : t ∈ Ioo (highArc i s y').lo (highArc i s y').hi) (hz : |t - (i : ℕ)| ≤ 1 / 5)
    (p : Icc (0 : ℝ × ℝ) 1) :
    bandPoint (highArc i s y') i s t ≠ (loopSquare B j).map p ∧
      bandPoint (highArc i s y') i s t ≠ (portSquare s' 0 (portLevel s') k a).map p := by
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  constructor <;> intro he
  · obtain ⟨-, ⟨h3, h4⟩, -⟩ := loopSquare_mem x y w B j p
    rw [← he] at h3 h4
    fin_cases j <;> cases s <;> simp [portLevel, bandPoint] at h3 h4 <;> linarith
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := portSquare_mem s' 0 (portLevel s') k a p
    rw [← he] at h1 h2 h3 h4
    rw [(highArc_data i s y').2.1] at ht
    have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have h5 := (highArc_x i s y' t).2.1 (by linarith)
    have h6 := (highArc_x i s y' t).2.2.1
    have hu := unit_pos
    fin_cases k <;> cases s <;> cases s' <;>
      simp [portLevel, bandPoint] at h1 h2 h3 h4 ht h5 h6 <;>
      first
        | linarith [ht.2]
        | linarith [ht.2, h6 (by linarith) (by linarith)]

end Band

end Canon.Skein.ProbeLayout

end
