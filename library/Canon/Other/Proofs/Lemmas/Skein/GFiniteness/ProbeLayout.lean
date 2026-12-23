import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeDiagrams
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepHeight

/-!
# The layout of probes

The strands and squares of the pictures of probes, with lengths across a band in units of
`1 / 128`. In a band the low strand runs up at `-2`, the high one down at `2`, and the loop has its
squares at `4` and at `-4`. Near the point `(u, h)` of a port there are three squares: a turn of
one strand, a square passing the other and, in a cut band, the end of the band, at heights in
units of `1 / 64` from `h`. In a sheet with `n` ports the arcs of low strands rise at `-10` from
their ports to a square above all of them, those of high strands at `10` from a square below.

## Main definitions

* `Canon.Skein.ProbeLayout.loopStrand`, `loopSquare`: a band with the loop.
* `Canon.Skein.ProbeLayout.turnSquare`, `passSquare`, `endSquare`, `cutStrand`: a port.
* `Canon.Skein.ProbeLayout.lowArc`, `highArc`, `lowSquare`, `highSquare`: the frame of a sheet.
-/

noncomputable section

open Set

namespace Canon.Skein

open RibbonExamples (Space)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

namespace PortBox

/-- The edge enters the vertex at the port. -/
def side : PortBox Coupon → Bool
  | .outgoing .. => false
  | .incoming .. => true

/-- The colour of the low strand at the port. -/
def lowColour : PortBox Coupon → κ
  | .outgoing x _ _ _ _ => x
  | .incoming x _ _ _ _ => x

/-- The colour of the high strand at the port. -/
def highColour : PortBox Coupon → κ
  | .outgoing _ y _ _ _ => y
  | .incoming _ y _ _ _ => y

/-- What the square turning a strand carries. -/
def turnLabel : PortBox Coupon → CouponLabel κ Coupon
  | .outgoing _ _ turn _ _ => ⟨_, _, turn⟩
  | .incoming _ _ _ _ turn => ⟨_, _, turn⟩

/-- What the square passing a strand carries. -/
def passLabel : PortBox Coupon → CouponLabel κ Coupon
  | .outgoing _ _ _ pass _ => ⟨_, _, pass⟩
  | .incoming _ _ _ pass _ => ⟨_, _, pass⟩

/-- What the square at the end of the cut band carries. -/
def bandLabel : PortBox Coupon → CouponLabel κ Coupon
  | .outgoing _ _ _ _ band => ⟨_, _, band⟩
  | .incoming _ _ band _ _ => ⟨_, _, band⟩

end PortBox

namespace ProbeLayout

/-- The unit of lengths across a band, also the length of all framing vectors. -/
def unit : ℝ := 1 / 128

/-- The unit is positive. -/
lemma unit_pos : 0 < unit := by norm_num [unit]

/-- A straight strand at a place. -/
def straight (e : TangleEnd κ) (c lo hi : ℝ) (h : lo < hi := by norm_num) : StepStrand κ :=
  .vertical e unit_pos c h

/-- A square given by its sides. -/
def rectangle (l r b t w : ℝ) (a : CouponLabel κ Coupon) (hl : l < r := by norm_num [unit])
    (hb : b < t := by norm_num [unit]) : FlatSquare κ Coupon :=
  ⟨!₂[l, b, w], r - l, t - b, a, sub_pos.2 hl, sub_pos.2 hb⟩

section Band

variable (x y w : κ)

/-- The strand of the loop from its bottom to its middle square, behind both strands. -/
def backArc : StepStrand κ where
  colour := w
  up := true
  lo := -13 / 20
  hi := -1 / 20
  width := unit
  x := twoRamps (4 * unit) (-4 * unit) (-3 / 5) (-3 / 8) (-4 * unit) (-3 / 8) (-3 / 20)
  w := twoRamps 0 (-1) (-16 / 25) (-3 / 5) 0 (-3 / 8) (-3 / 20)
  lo_lt_hi := by norm_num
  width_pos := unit_pos
  smooth_x := contDiff_twoRamps _ _ _ _ _ _ _
  smooth_w := contDiff_twoRamps _ _ _ _ _ _ _
  flat_lo := by constructor <;> apply deriv_twoRamps <;> norm_num
  flat_hi := by constructor <;> apply deriv_twoRamps <;> norm_num

/-- The strand of the loop from its middle square to its top, coming round to the front. -/
def frontArc : StepStrand κ where
  colour := w
  up := true
  lo := 1 / 20
  hi := 13 / 20
  width := unit
  x := twoRamps (-4 * unit) (4 * unit) (3 / 20) (3 / 8) (4 * unit) (3 / 8) (3 / 5)
  w := twoRamps (-1) 2 (7 / 100) (3 / 25) (-1) (3 / 5) (16 / 25)
  lo_lt_hi := by norm_num
  width_pos := unit_pos
  smooth_x := contDiff_twoRamps _ _ _ _ _ _ _
  smooth_w := contDiff_twoRamps _ _ _ _ _ _ _
  flat_lo := by constructor <;> apply deriv_twoRamps <;> norm_num
  flat_hi := by constructor <;> apply deriv_twoRamps <;> norm_num

/-- The strands of a band with the loop: the low strand in three parts from the turn at its start
to the pass at its end, the high strand in three parts between the other two port squares, and the
loop in three parts. -/
def loopStrand : Fin 9 → StepStrand κ :=
  ![straight (x, true) (-2 * unit) (-4 - 5 / 64) (-9 / 10),
    straight (x, true) (-2 * unit) (-17 / 20) (3 / 4),
    straight (x, true) (-2 * unit) (4 / 5) (4 + 3 / 64),
    straight (y, false) (2 * unit) (-4 - 3 / 64) (-4 / 5),
    straight (y, false) (2 * unit) (-3 / 4) (17 / 20),
    straight (y, false) (2 * unit) (9 / 10) (4 + 5 / 64),
    backArc w, frontArc w,
    straight (w, false) (5 * unit) (-13 / 20) (13 / 20)]

variable {x y w}

/-- The squares of a band with the loop, in the order of their heights. -/
def loopSquare (B : BandBoxes Coupon x y w) : Fin 7 → FlatSquare κ Coupon :=
  ![rectangle (-3 * unit) (-unit) (-9 / 10) (-17 / 20) 0 ⟨_, _, B.low⟩,
    rectangle unit (3 * unit) (-4 / 5) (-3 / 4) 0 ⟨_, _, B.high⟩,
    rectangle (3 * unit) (6 * unit) (-7 / 10) (-13 / 20) 0 ⟨_, _, B.bottom⟩,
    rectangle (-9 / 2 * unit) (-7 / 2 * unit) (-1 / 20) (1 / 20) (-1) ⟨_, _, B.middle⟩,
    rectangle (3 * unit) (6 * unit) (13 / 20) (7 / 10) 0 ⟨_, _, B.top⟩,
    rectangle (-3 * unit) (-unit) (3 / 4) (4 / 5) 0 ⟨_, _, B.lowAbove⟩,
    rectangle unit (3 * unit) (17 / 20) (9 / 10) 0 ⟨_, _, B.highAbove⟩]

end Band

section Port

variable (s : Bool) (u h : ℝ)

/-- The square that turns a strand at the port at `(u, h)` of an end with flag `s`. -/
def turnSquare (a : CouponLabel κ Coupon) : FlatSquare κ Coupon :=
  bif s then rectangle (u + unit) (u + 4 * unit) (h + 5 / 64) (h + 6 / 64) 0 a
      (by linarith [unit_pos]) (by linarith)
  else rectangle (u - 4 * unit) (u - unit) (h - 6 / 64) (h - 5 / 64) 0 a
      (by linarith [unit_pos]) (by linarith)

/-- The square that passes a strand at the port at `(u, h)`. -/
def passSquare (a : CouponLabel κ Coupon) : FlatSquare κ Coupon :=
  bif s then rectangle (u - 3 * unit) (u - unit) (h + 3 / 64) (h + 4 / 64) 0 a
      (by linarith [unit_pos]) (by linarith)
  else rectangle (u + unit) (u + 3 * unit) (h - 4 / 64) (h - 3 / 64) 0 a
      (by linarith [unit_pos]) (by linarith)

/-- The square at the end of a cut band at the port at `(u, h)`. -/
def endSquare (a : CouponLabel κ Coupon) : FlatSquare κ Coupon :=
  bif s then rectangle (u - 6 * unit) (u + 6 * unit) (h - 3 / 64) (h - 2 / 64) 0 a
      (by linarith [unit_pos]) (by linarith)
  else rectangle (u - 6 * unit) (u + 6 * unit) (h + 2 / 64) (h + 3 / 64) 0 a
      (by linarith [unit_pos]) (by linarith)

/-- The low and the high strand between the end of a cut band and the two other squares of the
port at `(u, h)`. -/
def cutStrand (x y : κ) : Fin 2 → StepStrand κ :=
  bif s then
    ![straight (x, true) (u - 2 * unit) (h - 2 / 64) (h + 3 / 64) (by linarith),
      straight (y, false) (u + 2 * unit) (h - 2 / 64) (h + 5 / 64) (by linarith)]
  else
    ![straight (x, true) (u - 2 * unit) (h - 5 / 64) (h + 2 / 64) (by linarith),
      straight (y, false) (u + 2 * unit) (h - 3 / 64) (h + 2 / 64) (by linarith)]

end Port

section Frame

variable {n : ℕ} (i : Fin n)

/-- The port `i` is below `n`. -/
private lemma succ_port_le (i : Fin n) : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt

/-- The arc of the low strand from the port `i` of an end with flag `s` to the square above all
ports. -/
def lowArc (s : Bool) (x : κ) : StepStrand κ :=
  bif s then
    { colour := x
      up := true
      lo := (i : ℕ) + 4 / 64
      hi := n + 2
      width := unit
      x := twoRamps ((i : ℕ) - 2 * unit) (-8 * unit) ((i : ℕ) + 9 / 128) ((i : ℕ) + 8 / 64)
        (10 * unit) (n + 1) (n + 3 / 2)
      w := fun _ => 0
      lo_lt_hi := by linarith [succ_port_le i]
      width_pos := unit_pos
      smooth_x := contDiff_twoRamps _ _ _ _ _ _ _
      smooth_w := contDiff_const
      flat_lo := ⟨deriv_twoRamps (by linarith) (by linarith) (.inl (by linarith))
        (.inl (by linarith [succ_port_le i])), deriv_const _ _⟩
      flat_hi := ⟨deriv_twoRamps (by linarith) (by linarith)
        (.inr (by linarith [succ_port_le i])) (.inr (by linarith)), deriv_const _ _⟩ }
  else
    { colour := x
      up := false
      lo := (i : ℕ) - 5 / 64
      hi := n + 2
      width := unit
      x := twoRamps ((i : ℕ) - 3 * unit) (-7 * unit) ((i : ℕ) - 9 / 128) ((i : ℕ) - 1 / 64)
        (10 * unit) (n + 1) (n + 3 / 2)
      w := fun _ => 0
      lo_lt_hi := by linarith [succ_port_le i]
      width_pos := unit_pos
      smooth_x := contDiff_twoRamps _ _ _ _ _ _ _
      smooth_w := contDiff_const
      flat_lo := ⟨deriv_twoRamps (by linarith) (by linarith) (.inl (by linarith))
        (.inl (by linarith [succ_port_le i])), deriv_const _ _⟩
      flat_hi := ⟨deriv_twoRamps (by linarith) (by linarith)
        (.inr (by linarith [succ_port_le i])) (.inr (by linarith)), deriv_const _ _⟩ }

/-- The arc of the high strand from the square below all ports to the port `i` of an end with
flag `s`. -/
def highArc (s : Bool) (y : κ) : StepStrand κ :=
  bif s then
    { colour := y
      up := true
      lo := -2
      hi := (i : ℕ) + 5 / 64
      width := unit
      x := twoRamps (i : ℕ) (10 * unit) (-19 / 10) (-3 / 2) (-7 * unit) ((i : ℕ) + 1 / 64)
        ((i : ℕ) + 9 / 128)
      w := fun _ => 0
      lo_lt_hi := by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
      width_pos := unit_pos
      smooth_x := contDiff_twoRamps _ _ _ _ _ _ _
      smooth_w := contDiff_const
      flat_lo := ⟨deriv_twoRamps (by norm_num) (by linarith) (.inl (by norm_num))
        (.inl (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])), deriv_const _ _⟩
      flat_hi := ⟨deriv_twoRamps (by norm_num) (by linarith)
        (.inr (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])) (.inr (by linarith)),
        deriv_const _ _⟩ }
  else
    { colour := y
      up := false
      lo := -2
      hi := (i : ℕ) - 4 / 64
      width := unit
      x := twoRamps (i : ℕ) (10 * unit) (-19 / 10) (-3 / 2) (-8 * unit) ((i : ℕ) - 7 / 64)
        ((i : ℕ) - 9 / 128)
      w := fun _ => 0
      lo_lt_hi := by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
      width_pos := unit_pos
      smooth_x := contDiff_twoRamps _ _ _ _ _ _ _
      smooth_w := contDiff_const
      flat_lo := ⟨deriv_twoRamps (by norm_num) (by linarith) (.inl (by norm_num))
        (.inl (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])), deriv_const _ _⟩
      flat_hi := ⟨deriv_twoRamps (by norm_num) (by linarith)
        (.inr (by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)])) (.inr (by linarith)),
        deriv_const _ _⟩ }

/-- The square below the ports of a sheet with `n` ports. -/
def highSquare (n : ℕ) (a : CouponLabel κ Coupon) : FlatSquare κ Coupon :=
  rectangle (-1) n (-3) (-2) 0 a (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The square above the ports of a sheet with `n` ports. -/
def lowSquare (n : ℕ) (a : CouponLabel κ Coupon) : FlatSquare κ Coupon :=
  rectangle (-1) n (n + 2) (n + 3) 0 a (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)

/-- The strands in the sheet of a vertex with cut bands: for each port its two arcs and the two
strands at the end of its band. -/
def sheetStrand (ps : List (PortBox Coupon)) : Fin ps.length × Fin 4 → StepStrand κ := fun a =>
  ![lowArc a.1 ps[a.1].side ps[a.1].lowColour, highArc a.1 ps[a.1].side ps[a.1].highColour,
    cutStrand ps[a.1].side (a.1 : ℕ) (a.1 : ℕ) ps[a.1].lowColour ps[a.1].highColour 0,
    cutStrand ps[a.1].side (a.1 : ℕ) (a.1 : ℕ) ps[a.1].lowColour ps[a.1].highColour 1] a.2

/-- The squares in the sheet of a vertex with cut bands: those below and above the ports, and for
each port its three. -/
def sheetSquare (ps : List (PortBox Coupon)) (high low : CouponLabel κ Coupon) :
    Bool ⊕ Fin ps.length × Fin 3 → FlatSquare κ Coupon :=
  Sum.elim (fun b => bif b then lowSquare ps.length low else highSquare ps.length high) fun a =>
    ![turnSquare ps[a.1].side (a.1 : ℕ) (a.1 : ℕ) ps[a.1].turnLabel,
      passSquare ps[a.1].side (a.1 : ℕ) (a.1 : ℕ) ps[a.1].passLabel,
      endSquare ps[a.1].side (a.1 : ℕ) (a.1 : ℕ) ps[a.1].bandLabel] a.2

end Frame

end ProbeLayout

end Canon.Skein

end
