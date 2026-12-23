import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.BandLayoutFacts

/-!
# Where the pieces at a port lie

The bounds, places and mutual positions, in the coordinates of a band, of the squares at its two
ports and of the strands of its cut.

## Main definitions

* `Canon.Skein.ProbeLayout.portSquare`: the three squares at a port as a family.

## Main statements

* `Canon.Skein.ProbeLayout.portSquare_mem`, `cutStrand_data`: where they lie.
* `Canon.Skein.ProbeLayout.portSquare_map_ne`, `loopStrand_ne_portSquare`,
  `cutStrand_ne_portSquare`: they are apart.
-/

noncomputable section

open Set

namespace Canon.Skein.ProbeLayout

open RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {x y w : κ}

/-- The turn, the pass and the end of a cut band at the port at `(c, h)`, as a family. -/
def portSquare (s : Bool) (c h : ℝ) (k : Fin 3) (a : CouponLabel κ Coupon) : FlatSquare κ Coupon :=
  ![turnSquare s c h a, passSquare s c h a, endSquare s c h a] k

/-- The sides of the squares at a port, from the port: across in units of `1 / 128` and along in
units of `1 / 64`. -/
theorem portSquare_mem (s : Bool) (c h : ℝ) (k : Fin 3) (a : CouponLabel κ Coupon)
    (p : Icc (0 : ℝ × ℝ) 1) :
    (portSquare s c h k a).map p 0 - c ∈ Icc
        (bif s then ![unit, -3 * unit, -6 * unit] k else ![-4 * unit, unit, -6 * unit] k)
        (bif s then ![4 * unit, -unit, 6 * unit] k else ![-unit, 3 * unit, 6 * unit] k) ∧
      (portSquare s c h k a).map p 1 - h ∈ Icc
        (bif s then ![5 / 64, 3 / 64, -3 / 64] k else ![-6 / 64, -4 / 64, 2 / 64] k)
        (bif s then ![6 / 64, 4 / 64, -2 / 64] k else ![-5 / 64, -3 / 64, 3 / 64] k) ∧
      (portSquare s c h k a).map p 2 = 0 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := (portSquare s c h k a).map_mem p
  rw [h5]
  simp only [mem_Icc]
  fin_cases k <;> cases s <;>
    simp [portSquare, turnSquare, passSquare, endSquare, rectangle] at h1 h2 h3 h4 ⊢ <;>
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The heights, ends and places of the strands of a cut band at a port. -/
theorem cutStrand_data (s : Bool) (c h : ℝ) (x y : κ) (k : Fin 2) :
    ((cutStrand s c h x y k).lo = h + (bif s then ![-2 / 64, -2 / 64] k
        else ![-5 / 64, -3 / 64] k) ∧
      (cutStrand s c h x y k).hi = h + (bif s then ![3 / 64, 5 / 64] k
        else ![2 / 64, 2 / 64] k)) ∧
      (cutStrand s c h x y k).tip = ![(x, true), (y, false)] k ∧
      ∀ t, (cutStrand s c h x y k).x t = c + ![-2 * unit, 2 * unit] k ∧
        (cutStrand s c h x y k).w t = 0 := by
  fin_cases k <;> cases s <;>
    simp [cutStrand, straight, StepStrand.vertical, StepStrand.tip] <;> norm_num <;> ring_nf <;>
    simp

/-- The strands of a cut band lie in the room of the band; the one of the low colour is low, the
other high. -/
theorem cutStrand_facts (s : Bool) (x y : κ) (k : Fin 2) {t : ℝ}
    (ht : t ∈ Icc (cutStrand s 0 (portLevel s) x y k).lo (cutStrand s 0 (portLevel s) x y k).hi) :
    (cutStrand s 0 (portLevel s) x y k).point t ∈ bandRoom ∧
      |(cutStrand s 0 (portLevel s) x y k).x t| ≤ 1 / 16 ∧
      (k = 0 → (cutStrand s 0 (portLevel s) x y k).x t ≤ 0 ∧
        (cutStrand s 0 (portLevel s) x y k).w t = 0 ∧ 2 ≤ |t|) ∧
      (k = 1 → 0 < (cutStrand s 0 (portLevel s) x y k).x t) := by
  obtain ⟨⟨h1, h2⟩, -, h3⟩ := cutStrand_data s 0 (portLevel s) x y k
  obtain ⟨e0, e2⟩ := h3 t
  rw [h1, h2] at ht
  obtain ⟨ht1, ht2⟩ := ht
  show (|(cutStrand s 0 (portLevel s) x y k).x t| ≤ 1 / 8 ∧ |t| ≤ 5 ∧
    |(cutStrand s 0 (portLevel s) x y k).w t| ≤ 2) ∧ _
  rw [e0, e2]
  fin_cases k <;> cases s <;> simp [portLevel, unit, abs_le, le_abs] at ht1 ht2 ⊢ <;> norm_num <;>
    first
      | exact ⟨⟨by linarith, by linarith⟩, .inl (by linarith)⟩
      | exact ⟨⟨by linarith, by linarith⟩, .inr (by linarith)⟩
      | exact ⟨by linarith, by linarith⟩

/-- The squares at the ports of a band lie in its room; those turning or passing the low strand are
low, those turning or passing the high strand high. -/
theorem portSquare_facts (s : Bool) (k : Fin 3) (a : CouponLabel κ Coupon)
    (p : Icc (0 : ℝ × ℝ) 1) :
    (portSquare s 0 (portLevel s) k a).map p ∈ bandRoom ∧
      |(portSquare s 0 (portLevel s) k a).map p 0| ≤ 1 / 16 ∧
      (k = (bif s then 1 else 0) → (portSquare s 0 (portLevel s) k a).map p 0 ≤ 0 ∧
        (portSquare s 0 (portLevel s) k a).map p 2 = 0 ∧
        2 ≤ |(portSquare s 0 (portLevel s) k a).map p 1|) ∧
      (k = (bif s then 0 else 1) → 0 < (portSquare s 0 (portLevel s) k a).map p 0) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := portSquare_mem s 0 (portLevel s) k a p
  show (|_| ≤ 1 / 8 ∧ |_| ≤ 5 ∧ |_| ≤ 2) ∧ _
  rw [h5]
  simp only [abs_le, le_abs]
  fin_cases k <;> cases s <;> simp [portLevel, unit] at h1 h2 h3 h4 ⊢ <;>
    norm_num at h1 h2 h3 h4 ⊢ <;>
    first
      | exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, by linarith, .inl (by linarith)⟩
      | exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, by linarith, .inr (by linarith)⟩
      | exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
          ⟨by linarith, by linarith⟩, by linarith⟩
      | exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
          by linarith, by linarith⟩

/-- Different squares at the ports of a band are apart. -/
theorem portSquare_map_ne {s s' : Bool} {k k' : Fin 3} (h : (s, k) ≠ (s', k'))
    (a a' : CouponLabel κ Coupon) (p q : Icc (0 : ℝ × ℝ) 1) :
    (portSquare s 0 (portLevel s) k a).map p ≠ (portSquare s' 0 (portLevel s') k' a').map q := by
  intro he
  obtain ⟨-, ⟨h3, h4⟩, -⟩ := portSquare_mem s 0 (portLevel s) k a p
  obtain ⟨-, ⟨k3, k4⟩, -⟩ := portSquare_mem s' 0 (portLevel s') k' a' q
  rw [he] at h3 h4
  fin_cases k <;> fin_cases k' <;> cases s <;> cases s' <;>
    simp [portLevel] at h h3 h4 k3 k4 <;> linarith

/-- The squares of a band with the loop are apart from those at its ports. -/
theorem loopSquare_ne_portSquare (B : BandBoxes Coupon x y w) (j : Fin 7) (s : Bool) (k : Fin 3)
    (a : CouponLabel κ Coupon) (p q : Icc (0 : ℝ × ℝ) 1) :
    (loopSquare B j).map p ≠ (portSquare s 0 (portLevel s) k a).map q := by
  intro he
  obtain ⟨-, ⟨h3, h4⟩, -⟩ := portSquare_mem s 0 (portLevel s) k a q
  obtain ⟨-, ⟨h5, h6⟩, -⟩ := loopSquare_mem x y w B j p
  rw [← he] at h3 h4
  fin_cases j <;> fin_cases k <;> cases s <;> simp [portLevel] at h3 h4 h5 h6 <;> linarith

/-- The inside of a strand of a band with the loop misses the turns and passes at its ports. -/
theorem loopStrand_ne_portSquare (x y w : κ) (i : Fin 9) (s : Bool) {k : Fin 3} (hk : k ≠ 2)
    (a : CouponLabel κ Coupon) {t : ℝ}
    (ht : t ∈ Ioo (loopStrand x y w i).lo (loopStrand x y w i).hi) (p : Icc (0 : ℝ × ℝ) 1) :
    (loopStrand x y w i).point t ≠ (portSquare s 0 (portLevel s) k a).map p := by
  intro he
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := portSquare_mem s 0 (portLevel s) k a p
  rw [← he] at h1 h2 h3 h4
  simp only [StepStrand.point_apply_zero, StepStrand.point_apply_one] at h1 h2 h3 h4
  simp only [loopStrand_lo, loopStrand_hi, mem_Ioo] at ht
  have hu := unit_pos
  by_cases h6 : i = 6
  · subst h6
    fin_cases k <;> cases s <;> simp [portLevel] at ht h3 h4 <;> linarith
  by_cases h7 : i = 7
  · subst h7
    fin_cases k <;> cases s <;> simp [portLevel] at ht h3 h4 <;> linarith
  rw [(loopStrand_straight x y w h6 h7 t).1] at h1 h2
  fin_cases i <;> fin_cases k <;> cases s <;>
    simp [portLevel] at hk ht h1 h2 h3 h4 h6 h7 <;> linarith

/-- Different strands of a cut band are apart. -/
theorem cutStrand_point_ne (x y x' y' : κ) {s s' : Bool} {k k' : Fin 2} (h : (s, k) ≠ (s', k'))
    {t t' : ℝ}
    (ht : t ∈ Icc (cutStrand s 0 (portLevel s) x y k).lo (cutStrand s 0 (portLevel s) x y k).hi)
    (ht' : t' ∈ Icc (cutStrand s' 0 (portLevel s') x' y' k').lo
      (cutStrand s' 0 (portLevel s') x' y' k').hi) :
    (cutStrand s 0 (portLevel s) x y k).point t ≠
      (cutStrand s' 0 (portLevel s') x' y' k').point t' := by
  intro he
  obtain rfl : t = t' := congrArg (fun p : Space => p 1) he
  obtain ⟨⟨h1, h2⟩, -, h3⟩ := cutStrand_data s 0 (portLevel s) x y k
  obtain ⟨⟨h1', h2'⟩, -, h3'⟩ := cutStrand_data s' 0 (portLevel s') x' y' k'
  have hx : (cutStrand s 0 (portLevel s) x y k).x t =
      (cutStrand s' 0 (portLevel s') x' y' k').x t := congrArg (fun p : Space => p 0) he
  rw [(h3 t).1, (h3' t).1] at hx
  rw [h1, h2] at ht
  rw [h1', h2'] at ht'
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨ht3, ht4⟩ := ht'
  have hu := unit_pos
  fin_cases k <;> fin_cases k' <;> cases s <;> cases s' <;>
    simp [portLevel] at h hx ht1 ht2 ht3 ht4 <;> linarith

/-- The inside of a strand of a cut band misses the squares at the ports. -/
theorem cutStrand_ne_portSquare (x y : κ) (s s' : Bool) (k : Fin 2) (k' : Fin 3)
    (a : CouponLabel κ Coupon) {t : ℝ}
    (ht : t ∈ Ioo (cutStrand s 0 (portLevel s) x y k).lo (cutStrand s 0 (portLevel s) x y k).hi)
    (p : Icc (0 : ℝ × ℝ) 1) :
    (cutStrand s 0 (portLevel s) x y k).point t ≠
      (portSquare s' 0 (portLevel s') k' a).map p := by
  intro he
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := portSquare_mem s' 0 (portLevel s') k' a p
  obtain ⟨⟨e1, e2⟩, -, e3⟩ := cutStrand_data s 0 (portLevel s) x y k
  rw [← he] at h1 h2 h3 h4
  simp only [StepStrand.point_apply_zero, StepStrand.point_apply_one] at h1 h2 h3 h4
  rw [(e3 t).1] at h1 h2
  rw [e1, e2] at ht
  obtain ⟨ht1, ht2⟩ := ht
  have hu := unit_pos
  fin_cases k <;> fin_cases k' <;> cases s <;> cases s' <;>
    simp [portLevel] at h1 h2 h3 h4 ht1 ht2 <;> linarith

end Canon.Skein.ProbeLayout

end
