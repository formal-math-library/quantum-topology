import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeCharts
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeLayout

/-!
# Where the pieces of a band with a loop lie

The bounds, places and mutual positions of the strands and squares of a band with a loop in the
layout of probes.

## Main statements

* `Canon.Skein.ProbeLayout.loopStrand_facts`, `loopSquare_facts`: where they lie.
* `Canon.Skein.ProbeLayout.loopStrand_point_ne`, `loopSquare_map_ne`,
  `loopStrand_ne_loopSquare`: they are apart.
-/

noncomputable section

open Set

namespace Canon.Skein.ProbeLayout

open RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {x y w : κ}

/-- The places of the back arc: it stays between the squares of the loop, moves behind the low and
high strands, and has full depth wherever it is strictly between its two ends. -/
theorem backArc_facts (w : κ) (t : ℝ) :
    ((backArc w).x t ∈ Icc (-4 * unit) (4 * unit) ∧ (backArc w).w t ∈ Icc (-1 : ℝ) 0) ∧
      (-4 * unit < (backArc w).x t → (backArc w).x t < 4 * unit → (backArc w).w t = -1) ∧
      ((backArc w).x t ≤ 0 → (backArc w).w t = -1) ∧
      (t ≤ -3 / 5 → (backArc w).x t = 4 * unit) ∧
      (-3 / 20 ≤ t → (backArc w).x t = -4 * unit) ∧
      (-3 / 5 ≤ t → (backArc w).w t = -1) ∧
      (t ≤ -16 / 25 → (backArc w).w t = 0) := by
  obtain ⟨h1, h2⟩ := heightRamp_mem (-3 / 5) (-3 / 8) t
  obtain ⟨h3, h4⟩ := heightRamp_mem (-3 / 8) (-3 / 20) t
  obtain ⟨h5, h6⟩ := heightRamp_mem (-16 / 25) (-3 / 5) t
  have hu := unit_pos
  simp only [backArc, twoRamps, mem_Icc, zero_mul, add_zero, zero_add]
  refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by linarith, by linarith⟩, fun _ h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases le_or_gt t (-3 / 5) with ht | ht
    · rw [heightRamp_of_le (by norm_num) ht, heightRamp_of_le (by norm_num) (by linarith)] at h
      linarith
    · rw [heightRamp_of_ge (by norm_num) ht.le]
      norm_num
  · rcases le_or_gt t (-3 / 5) with ht | ht
    · rw [heightRamp_of_le (by norm_num) ht, heightRamp_of_le (by norm_num) (by linarith)] at h
      linarith
    · rw [heightRamp_of_ge (by norm_num) ht.le]
      norm_num
  · rw [heightRamp_of_le (by norm_num) h, heightRamp_of_le (by norm_num) (by linarith)]
    ring
  · rw [heightRamp_of_ge (by norm_num) h, heightRamp_of_ge (by norm_num) (by linarith)]
    ring
  · rw [heightRamp_of_ge (by norm_num) h]
    norm_num
  · rw [heightRamp_of_le (by norm_num) h]
    norm_num

/-- The places of the front arc: it comes round at the left, moves in front of the low and high
strands, and has full depth wherever it is strictly between its two ends. -/
theorem frontArc_facts (w : κ) (t : ℝ) :
    ((frontArc w).x t ∈ Icc (-4 * unit) (4 * unit) ∧ (frontArc w).w t ∈ Icc (-2 : ℝ) 1) ∧
      (-4 * unit < (frontArc w).x t → (frontArc w).x t < 4 * unit → (frontArc w).w t = 1) ∧
      ((frontArc w).x t ≤ 0 → (frontArc w).x t = -4 * unit ∨ (frontArc w).w t = 1) ∧
      (t ≤ 3 / 20 → (frontArc w).x t = -4 * unit) ∧
      (3 / 5 ≤ t → (frontArc w).x t = 4 * unit) ∧
      (t ≤ 7 / 100 → (frontArc w).w t = -1) ∧
      (16 / 25 ≤ t → (frontArc w).w t = 0) ∧
      (3 / 25 ≤ t → t ≤ 3 / 5 → (frontArc w).w t = 1) := by
  obtain ⟨h1, h2⟩ := heightRamp_mem (3 / 20) (3 / 8) t
  obtain ⟨h3, h4⟩ := heightRamp_mem (3 / 8) (3 / 5) t
  obtain ⟨h5, h6⟩ := heightRamp_mem (7 / 100) (3 / 25) t
  obtain ⟨h7, h8⟩ := heightRamp_mem (3 / 5) (16 / 25) t
  have hu := unit_pos
  simp only [frontArc, twoRamps, mem_Icc]
  refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by linarith, by linarith⟩, fun h h' => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h h' => ?_⟩
  · rcases le_or_gt t (3 / 20) with ht | ht
    · rw [heightRamp_of_le (by norm_num) ht, heightRamp_of_le (by norm_num) (by linarith)] at h
      linarith
    rcases le_or_gt (3 / 5) t with ht' | ht'
    · rw [heightRamp_of_ge (by norm_num) ht', heightRamp_of_ge (by norm_num) (by linarith)] at h'
      linarith
    · rw [heightRamp_of_ge (by norm_num) (show (3 / 25 : ℝ) ≤ t by linarith),
        heightRamp_of_le (by norm_num) ht'.le]
      norm_num
  · rcases le_or_gt t (3 / 20) with ht | ht
    · left
      rw [heightRamp_of_le (by norm_num) ht, heightRamp_of_le (by norm_num) (by linarith)]
      ring
    rcases le_or_gt (3 / 5) t with ht' | ht'
    · rw [heightRamp_of_ge (by norm_num) ht', heightRamp_of_ge (by norm_num) (by linarith)] at h
      linarith
    · right
      rw [heightRamp_of_ge (by norm_num) (show (3 / 25 : ℝ) ≤ t by linarith),
        heightRamp_of_le (by norm_num) ht'.le]
      norm_num
  · rw [heightRamp_of_le (by norm_num) h, heightRamp_of_le (by norm_num) (by linarith)]
    ring
  · rw [heightRamp_of_ge (by norm_num) h, heightRamp_of_ge (by norm_num) (by linarith)]
    ring
  · rw [heightRamp_of_le (by norm_num) h, heightRamp_of_le (by norm_num) (by linarith)]
    norm_num
  · rw [heightRamp_of_ge (by norm_num) h, heightRamp_of_ge (by norm_num) (by linarith)]
    norm_num
  · rw [heightRamp_of_ge (by norm_num) h, heightRamp_of_le (by norm_num) h']
    norm_num

variable (x y w)

/-- The lowest heights of the strands of a band with the loop. -/
@[simp] theorem loopStrand_lo (i : Fin 9) : (loopStrand x y w i).lo =
    ![-4 - 5 / 64, -17 / 20, 4 / 5, -4 - 3 / 64, -3 / 4, 9 / 10, -13 / 20, 1 / 20, -13 / 20] i := by
  fin_cases i <;> rfl

/-- The highest heights of the strands of a band with the loop. -/
@[simp] theorem loopStrand_hi (i : Fin 9) : (loopStrand x y w i).hi =
    ![-9 / 10, 3 / 4, 4 + 3 / 64, -4 / 5, 17 / 20, 4 + 5 / 64, -1 / 20, 13 / 20, 13 / 20] i := by
  fin_cases i <;> rfl

/-- The ends of the strands of a band with the loop. -/
@[simp] theorem loopStrand_tip (i : Fin 9) : (loopStrand x y w i).tip =
    ![(x, true), (x, true), (x, true), (y, false), (y, false), (y, false), (w, true), (w, true),
      (w, false)] i := by
  fin_cases i <;> rfl

/-- The straight strands of a band with the loop stand at their places, in the plane. -/
theorem loopStrand_straight {i : Fin 9} (h6 : i ≠ 6) (h7 : i ≠ 7) (t : ℝ) :
    (loopStrand x y w i).x t = ![-2 * unit, -2 * unit, -2 * unit, 2 * unit, 2 * unit, 2 * unit,
      0, 0, 5 * unit] i ∧ (loopStrand x y w i).w t = 0 := by
  fin_cases i <;> simp_all [loopStrand, straight, StepStrand.vertical]

/-- The strands of a band with the loop lie in the room of the band; the low strand is low, the
others are high or deep, or far at the left near the middle. -/
theorem loopStrand_facts (i : Fin 9) {t : ℝ}
    (ht : t ∈ Icc (loopStrand x y w i).lo (loopStrand x y w i).hi) :
    (loopStrand x y w i).point t ∈ bandRoom ∧ |(loopStrand x y w i).x t| ≤ 1 / 16 ∧
      ((i : ℕ) < 3 → (loopStrand x y w i).x t ≤ 0 ∧ (loopStrand x y w i).w t = 0 ∧
        -(3 / 128) ≤ (loopStrand x y w i).x t) ∧
      (3 ≤ (i : ℕ) → 0 < (loopStrand x y w i).x t ∨ |t| ≤ 1 ∧
        (1 / 2 ≤ |(loopStrand x y w i).w t| ∨ (loopStrand x y w i).x t ≤ -(1 / 32))) := by
  simp only [loopStrand_lo, loopStrand_hi, mem_Icc] at ht
  show (|(loopStrand x y w i).x t| ≤ 1 / 8 ∧ |t| ≤ 5 ∧ |(loopStrand x y w i).w t| ≤ 2) ∧ _
  have hu : unit = 1 / 128 := rfl
  by_cases h6 : i = 6
  · subst h6
    obtain ⟨⟨⟨a, b⟩, c, d⟩, -, e, -⟩ := backArc_facts w t
    simp only [Matrix.cons_val] at ht
    rw [show (loopStrand x y w 6).x t = (backArc w).x t from rfl,
      show (loopStrand x y w 6).w t = (backArc w).w t from rfl]
    refine ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      fun h => absurd h (by decide),
      fun _ => (lt_or_ge 0 ((backArc w).x t)).imp id fun h =>
        ⟨abs_le.2 ⟨by linarith, by linarith⟩, .inl (by rw [e h]; norm_num)⟩⟩
  by_cases h7 : i = 7
  · subst h7
    obtain ⟨⟨⟨a, b⟩, c, d⟩, -, e, -⟩ := frontArc_facts w t
    simp only [Matrix.cons_val] at ht
    rw [show (loopStrand x y w 7).x t = (frontArc w).x t from rfl,
      show (loopStrand x y w 7).w t = (frontArc w).w t from rfl]
    refine ⟨⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      fun h => absurd h (by decide),
      fun _ => (lt_or_ge 0 ((frontArc w).x t)).imp id fun h =>
        ⟨abs_le.2 ⟨by linarith, by linarith⟩, (e h).elim
          (fun h' => .inr (by rw [h', hu]; norm_num)) fun h' => .inl (by rw [h']; norm_num)⟩⟩
  obtain ⟨a, b⟩ := loopStrand_straight x y w h6 h7 t
  rw [a, b]
  simp only [abs_le]
  fin_cases i <;> simp [hu] at * <;> norm_num <;> constructor <;> linarith

/-- A straight strand of a band with the loop is apart from one of its arcs. -/
private lemma straight_ne_arc {i : Fin 9} (h6 : i ≠ 6) (h7 : i ≠ 7) {k : Fin 9}
    (hk : k = 6 ∨ k = 7) (t : ℝ) :
    (loopStrand x y w i).point t ≠ (loopStrand x y w k).point t := by
  intro he
  obtain ⟨a, b⟩ := loopStrand_straight x y w h6 h7 t
  have hx : (loopStrand x y w i).x t = (loopStrand x y w k).x t :=
    congrArg (fun p : Space => p 0) he
  have hw : (loopStrand x y w i).w t = (loopStrand x y w k).w t :=
    congrArg (fun p : Space => p 2) he
  rw [a] at hx
  rw [b] at hw
  have hu := unit_pos
  rcases hk with rfl | rfl
  · obtain ⟨⟨⟨hl, hr⟩, -⟩, h, -⟩ := backArc_facts w t
    change _ = (backArc w).x t at hx
    change _ = (backArc w).w t at hw
    fin_cases i <;> simp at hx h6 h7 <;>
      first | linarith | linarith [h (by linarith) (by linarith)]
  · obtain ⟨⟨⟨hl, hr⟩, -⟩, h, -⟩ := frontArc_facts w t
    change _ = (frontArc w).x t at hx
    change _ = (frontArc w).w t at hw
    fin_cases i <;> simp at hx h6 h7 <;>
      first | linarith | linarith [h (by linarith) (by linarith)]

/-- Different strands of a band with the loop are apart. -/
theorem loopStrand_point_ne {i j : Fin 9} (hij : i ≠ j) {t t' : ℝ}
    (ht : t ∈ Icc (loopStrand x y w i).lo (loopStrand x y w i).hi)
    (ht' : t' ∈ Icc (loopStrand x y w j).lo (loopStrand x y w j).hi) :
    (loopStrand x y w i).point t ≠ (loopStrand x y w j).point t' := by
  intro he
  obtain rfl : t = t' := congrArg (fun p : Space => p 1) he
  simp only [loopStrand_lo, loopStrand_hi, mem_Icc] at ht ht'
  have hu := unit_pos
  by_cases hi : i = 6 ∨ i = 7
  · by_cases hj : j = 6 ∨ j = 7
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp at hij ht ht' <;> linarith
    · exact straight_ne_arc x y w (fun h => hj (.inl h)) (fun h => hj (.inr h)) hi t he.symm
  by_cases hj : j = 6 ∨ j = 7
  · exact straight_ne_arc x y w (fun h => hi (.inl h)) (fun h => hi (.inr h)) hj t he
  rw [not_or] at hi hj
  have hx : (loopStrand x y w i).x t = (loopStrand x y w j).x t :=
    congrArg (fun p : Space => p 0) he
  rw [(loopStrand_straight x y w hi.1 hi.2 t).1, (loopStrand_straight x y w hj.1 hj.2 t).1] at hx
  fin_cases i <;> fin_cases j <;> simp at hi hj hij hx ht ht' <;> linarith

/-- The sides of the squares of a band with the loop. -/
theorem loopSquare_mem (B : BandBoxes Coupon x y w) (j : Fin 7) (p : Icc (0 : ℝ × ℝ) 1) :
    (loopSquare B j).map p 0 ∈ Icc
        (![-3 * unit, unit, 3 * unit, -9 / 2 * unit, 3 * unit, -3 * unit, unit] j)
        (![-unit, 3 * unit, 6 * unit, -7 / 2 * unit, 6 * unit, -unit, 3 * unit] j) ∧
      (loopSquare B j).map p 1 ∈ Icc
        (![-9 / 10, -4 / 5, -7 / 10, -1 / 20, 13 / 20, 3 / 4, 17 / 20] j)
        (![-17 / 20, -3 / 4, -13 / 20, 1 / 20, 7 / 10, 4 / 5, 9 / 10] j) ∧
      (loopSquare B j).map p 2 = ![0, 0, 0, -1, 0, 0, 0] j := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := (loopSquare B j).map_mem p
  simp only [h5, mem_Icc]
  fin_cases j <;> simp [loopSquare, rectangle] at h1 h2 h3 h4 ⊢ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The squares of a band with the loop lie in the room of the band; the two on the low strand are
low and the others high or deep. -/
theorem loopSquare_facts (B : BandBoxes Coupon x y w) (j : Fin 7) (p : Icc (0 : ℝ × ℝ) 1) :
    (loopSquare B j).map p ∈ bandRoom ∧ |(loopSquare B j).map p 0| ≤ 1 / 16 ∧
      (j = 0 ∨ j = 5 → (loopSquare B j).map p 0 ≤ 0 ∧ (loopSquare B j).map p 2 = 0 ∧
        -(3 / 128) ≤ (loopSquare B j).map p 0) ∧
      (j ≠ 0 → j ≠ 5 → 0 < (loopSquare B j).map p 0 ∨
        |(loopSquare B j).map p 1| ≤ 1 ∧ (1 / 2 ≤ |(loopSquare B j).map p 2| ∨
          (loopSquare B j).map p 0 ≤ -(1 / 32))) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := loopSquare_mem x y w B j p
  show (|_| ≤ 1 / 8 ∧ |_| ≤ 5 ∧ |_| ≤ 2) ∧ _
  rw [h5]
  simp only [abs_le]
  fin_cases j <;> simp [unit] at h1 h2 h3 h4 ⊢ <;> norm_num at h1 h2 h3 h4 ⊢ <;>
    refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ?_⟩ <;>
    first
      | linarith
      | exact ⟨by linarith, by linarith⟩
      | exact .inl (by linarith)
      | exact .inr ⟨by linarith, by linarith⟩

/-- Different squares of a band with the loop are apart. -/
theorem loopSquare_map_ne (B : BandBoxes Coupon x y w) {j j' : Fin 7} (h : j ≠ j')
    (p q : Icc (0 : ℝ × ℝ) 1) : (loopSquare B j).map p ≠ (loopSquare B j').map q := by
  intro he
  obtain ⟨-, ⟨h3, h4⟩, -⟩ := loopSquare_mem x y w B j p
  obtain ⟨-, ⟨k3, k4⟩, -⟩ := loopSquare_mem x y w B j' q
  rw [he] at h3 h4
  fin_cases j <;> fin_cases j' <;> simp at h h3 h4 k3 k4 <;> linarith

/-- The inside of a strand of a band with the loop misses the squares. -/
theorem loopStrand_ne_loopSquare (B : BandBoxes Coupon x y w) (i : Fin 9) (j : Fin 7) {t : ℝ}
    (ht : t ∈ Ioo (loopStrand x y w i).lo (loopStrand x y w i).hi) (p : Icc (0 : ℝ × ℝ) 1) :
    (loopStrand x y w i).point t ≠ (loopSquare B j).map p := by
  intro he
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := loopSquare_mem x y w B j p
  rw [← he] at h1 h2 h3 h4
  simp only [StepStrand.point_apply_zero, StepStrand.point_apply_one] at h1 h2 h3 h4
  simp only [loopStrand_lo, loopStrand_hi, mem_Ioo] at ht
  have hu := unit_pos
  by_cases h6 : i = 6
  · subst h6
    fin_cases j <;> simp at ht h3 h4 <;> linarith
  by_cases h7 : i = 7
  · subst h7
    fin_cases j <;> simp at ht h3 h4 <;> linarith
  rw [(loopStrand_straight x y w h6 h7 t).1] at h1 h2
  fin_cases i <;> fin_cases j <;> simp at ht h1 h2 h3 h4 h6 h7 <;> linarith

end Canon.Skein.ProbeLayout

end
