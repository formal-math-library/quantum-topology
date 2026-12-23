/-
Tests for labelled planar tangles.
-/
import Canon.PlanarAlgebra.Tangle
import Canon.Lemmas.PlanarAlgebra.SliceOperators
import Canon.Lemmas.PlanarAlgebra.Bend
import Canon.Lemmas.PlanarAlgebra.AddStrandInjective

/-!
# Tests for labelled planar tangles

The lists of slices that fit, the isotopies that hold between small tangles, the invariance of
the tensor evaluation under the isotopy moves, and tangles that this evaluation tells apart.
A count of turning points weighted by the shading tells apart tangles that differ only in the
plane, such as nested loops and loops side by side, and the labels of the boxes are invariants.
The last section leads end points around the sides of the rectangle: the tangles of a rectangle
with any numbers of end points on its two edges, and with either shading of its far left region,
correspond to the tangles of a rectangle with equally many end points on the two edges and an
unshaded far left region, except for the closed networks whose outer region is shaded.
-/

namespace PlanarAlgebraB

namespace TangleSanity

open WordCalc

universe u

/-! ### Lists of slices that fit between two rows of end points -/

/-- A cup uses two end points of the row above it. -/
theorem valid_cup : Valid (L := fun _ => Unit) false 4 [Slice.cup 1] 2 := by decide

/-- A cup may use the last two end points. -/
theorem valid_cup_last : Valid (L := fun _ => Unit) false 3 [Slice.cup 1] 1 := by decide

/-- A cup does not fit when only one end point is left at its place. -/
theorem not_valid_cup : ¬ Valid (L := fun _ => Unit) false 2 [Slice.cup 1] 0 := by decide

/-- A cap may sit at the far right and creates two end points. -/
theorem valid_cap : Valid (L := fun _ => Unit) false 2 [Slice.cap 2] 4 := by decide

/-- A cap does not fit beyond the far right. -/
theorem not_valid_cap : ¬ Valid (L := fun _ => Unit) false 2 [Slice.cap 3] 4 := by decide

/-- A cap creates two end points, not none. -/
theorem not_valid_cap_count : ¬ Valid (L := fun _ => Unit) false 2 [Slice.cap 0] 2 := by decide

/-- A closed loop fits in the empty rectangle. -/
theorem valid_loop : Valid (L := fun _ => Unit) false 0 [Slice.cap 0, Slice.cup 0] 0 := by
  decide

/-- A box with two strings above and below fits at the far left of an unshaded rectangle. -/
theorem valid_box : Valid (L := fun _ => Unit) false 3 [Slice.box 0 (k := 2) ()] 3 := by decide

/-- A box needs as many end points as it has strings. -/
theorem not_valid_box_size : ¬ Valid (L := fun _ => Unit) false 3 [Slice.box 2 (k := 2) ()] 3 := by
  decide

/-- A box does not fit with a shaded region on its left. -/
theorem not_valid_box_shaded : ¬ Valid (L := fun _ => Unit) false 3 [Slice.box 1 (k := 2) ()] 3 := by
  decide

/-- A box fits after one string when the far left region is shaded. -/
theorem valid_box_shaded : Valid (L := fun _ => Unit) true 3 [Slice.box 1 (k := 2) ()] 3 := by
  decide

/-- A box fits after two strings of an unshaded rectangle. -/
theorem valid_box_two : Valid (L := fun _ => Unit) false 4 [Slice.box 2 (k := 2) ()] 4 := by
  decide

/-- The shading alternates from string to string. -/
theorem shade_values : shade false 0 = false ∧ shade false 1 = true ∧ shade false 2 = false ∧
    shade true 1 = false ∧ shade true 3 = false := by decide

/-- The two zigzags fit on one string. -/
theorem valid_zigzags : Valid (L := fun _ => Unit) false 1 [Slice.cap 0, Slice.cup 1] 1 ∧
    Valid (L := fun _ => Unit) false 1 [Slice.cap 1, Slice.cup 0] 1 := by decide

/-- The two full turns of a box with one string above and below fit on one string. -/
theorem valid_full_turns :
    Valid (L := fun _ => Unit) false 1
      [Slice.cap 0, Slice.cap 1, Slice.box 2 (k := 1) (), Slice.cup 2, Slice.cup 1] 1 ∧
    Valid (L := fun _ => Unit) false 1
      [Slice.cap 1, Slice.cap 2, Slice.box 2 (k := 1) (), Slice.cup 1, Slice.cup 0] 1 := by
  decide

variable {L : ℕ → Type u}

/-! ### Which single slices are tangles -/

/-- A single cup with `i` strings on its left is a tangle from `c` to `c'` end points exactly
when it finds two end points at its place and `c'` is two less than `c`. -/
theorem exists_ofWord_cup_iff (s : Bool) (i c c' : ℕ) :
    (∃ (T : TangleB L s c c') (h : Valid s c [Slice.cup i] c'), T = TangleB.ofWord [Slice.cup i] h) ↔
      i + 2 ≤ c ∧ c' + 2 = c := by
  constructor
  · rintro ⟨-, h, -⟩
    have h1 : i + 2 ≤ c := h.1
    have h2 : c - 2 + 0 = c' := h.2
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨h1, by show c - 2 + 0 = c'; omega⟩, rfl⟩

/-- A single cap with `i` strings on its left is a tangle from `c` to `c'` end points exactly
when `i` is at most `c` and `c'` is two more than `c`. -/
theorem exists_ofWord_cap_iff (s : Bool) (i c c' : ℕ) :
    (∃ (T : TangleB L s c c') (h : Valid s c [Slice.cap i] c'), T = TangleB.ofWord [Slice.cap i] h) ↔
      i ≤ c ∧ c' = c + 2 := by
  constructor
  · rintro ⟨-, h, -⟩
    have h1 : i ≤ c := h.1
    have h2 : c - 0 + 2 = c' := h.2
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨h1, by show c - 0 + 2 = c'; omega⟩, rfl⟩

/-- A single box with `k` strings above and below and `i` strings on its left is a tangle from
`c` to `c'` end points exactly when it finds `k` end points at its place, the region on its
left is unshaded, and `c'` is `c`. -/
theorem exists_ofWord_box_iff (s : Bool) {k : ℕ} (x : L k) (i c c' : ℕ) :
    (∃ (T : TangleB L s c c') (h : Valid s c [Slice.box i x] c'),
        T = TangleB.ofWord [Slice.box i x] h) ↔
      i + k ≤ c ∧ shade s i = false ∧ c' = c := by
  constructor
  · rintro ⟨-, h, -⟩
    have h1 : i + k ≤ c := h.1.1
    have h2 : shade s i = false := h.1.2
    have h3 : c - k + k = c' := h.2
    exact ⟨h1, h2, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, ⟨⟨h1, h2⟩, by show c - k + k = c'; omega⟩, rfl⟩

/-- With unshaded far left region, a box after one string is no tangle, since the region on
its left is shaded; with shaded far left region it is one. -/
theorem box_after_one_string (x : L 2) :
    (¬ ∃ (T : TangleB L false 3 3) (h : Valid false 3 [Slice.box 1 x] 3),
        T = TangleB.ofWord [Slice.box 1 x] h) ∧
      ∃ (T : TangleB L true 3 3) (h : Valid true 3 [Slice.box 1 x] 3),
        T = TangleB.ofWord [Slice.box 1 x] h := by
  rw [exists_ofWord_box_iff, exists_ofWord_box_iff]
  decide

/-- The identity tangle is the class of the empty list of slices. -/
theorem one_eq_ofWord {s : Bool} {k : ℕ} (h : Valid (L := L) s k [] k) :
    (1 : TangleB L s k k) = TangleB.ofWord [] h :=
  rfl

/-- A list of slices that is a tangle is also a tangle with one more end point on the right of
each edge: the new string is straight and touches no slice. -/
theorem exists_ofWord_succ {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    ∃ (T : TangleB L s (a + 1) (b + 1)) (h' : Valid s (a + 1) w (b + 1)),
      T = TangleB.ofWord w h' := by
  suffices h' : Valid s (a + 1) w (b + 1) from ⟨_, h', rfl⟩
  induction w generalizing a with
  | nil =>
    have e : a = b := h
    exact congrArg (· + 1) e
  | cons g w ih =>
    obtain ⟨i, (_ | _) | x⟩ := g
    · have h1 : i + 2 ≤ a := h.1
      have e : a + 1 - 2 + 0 = a - 2 + 0 + 1 := by omega
      refine ⟨Nat.le_succ_of_le h1, ?_⟩
      show Valid s (a + 1 - 2 + 0) w (b + 1)
      rw [e]
      exact ih h.2
    · have h1 : i ≤ a := h.1
      have e : a + 1 - 0 + 2 = a - 0 + 2 + 1 := by omega
      refine ⟨Nat.le_succ_of_le h1, ?_⟩
      show Valid s (a + 1 - 0 + 2) w (b + 1)
      rw [e]
      exact ih h.2
    · have h1 : i + x.1 ≤ a := h.1.1
      have e : a + 1 - x.1 + x.1 = a - x.1 + x.1 + 1 := by omega
      refine ⟨⟨Nat.le_succ_of_le h1, h.1.2⟩, ?_⟩
      show Valid s (a + 1 - x.1 + x.1) w (b + 1)
      rw [e]
      exact ih h.2

/-! ### Isotopies between small tangles -/

/-- A zigzag on the left of a string is isotopic to the straight string. -/
theorem zigzag_left (h : Valid (L := L) false 1 [Slice.cap 0, Slice.cup 1] 1) :
    TangleB.ofWord [Slice.cap 0, Slice.cup 1] h = 1 :=
  Quot.sound ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩

/-- A zigzag on the right of a string is isotopic to the straight string. -/
theorem zigzag_right (h : Valid (L := L) false 1 [Slice.cap 1, Slice.cup 0] 1) :
    TangleB.ofWord [Slice.cap 1, Slice.cup 0] h = 1 :=
  Quot.sound ⟨[], [], _, [], rfl, rfl, Or.inl ⟨⟨0, Or.inr rfl⟩, rfl⟩⟩

/-- Two loops one above the other are isotopic to two loops side by side. -/
theorem loops_exchange
    (h : Valid (L := L) false 0 [Slice.cap 0, Slice.cup 0, Slice.cap 0, Slice.cup 0] 0)
    (h' : Valid (L := L) false 0 [Slice.cap 0, Slice.cap 2, Slice.cup 0, Slice.cup 0] 0) :
    TangleB.ofWord [Slice.cap 0, Slice.cup 0, Slice.cap 0, Slice.cup 0] h =
      TangleB.ofWord [Slice.cap 0, Slice.cap 2, Slice.cup 0, Slice.cup 0] h' :=
  Quot.sound ⟨[Slice.cap 0], [Slice.cup 0], _, _, rfl, rfl,
    Or.inr (Or.inl ⟨Slice.cup 0, Sum.inl true, 0, rfl, rfl⟩)⟩

/-- A box on the left and a box on the right of it exchange heights. -/
theorem boxes_exchange (x y : L 1)
    (h : Valid (L := L) false 3 [Slice.box 0 x, Slice.box 2 y] 3)
    (h' : Valid (L := L) false 3 [Slice.box 2 y, Slice.box 0 x] 3) :
    TangleB.ofWord [Slice.box 0 x, Slice.box 2 y] h = TangleB.ofWord [Slice.box 2 y, Slice.box 0 x] h' :=
  Quot.sound ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inl ⟨Slice.box 0 x, Sum.inr ⟨1, y⟩, 1, rfl, rfl⟩)⟩

/-- With shaded far left region the boxes sit after an odd number of strings; two of them
exchange heights. -/
theorem boxes_exchange_shaded (x y : L 1)
    (h : Valid (L := L) true 4 [Slice.box 1 x, Slice.box 3 y] 4)
    (h' : Valid (L := L) true 4 [Slice.box 3 y, Slice.box 1 x] 4) :
    TangleB.ofWord [Slice.box 1 x, Slice.box 3 y] h = TangleB.ofWord [Slice.box 3 y, Slice.box 1 x] h' :=
  Quot.sound ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inl ⟨Slice.box 1 x, Sum.inr ⟨1, y⟩, 1, rfl, rfl⟩)⟩

/-- With shaded far left region a box after one string is isotopic to itself after a full
turn. -/
theorem full_turn_shaded (x : L 1) (h : Valid (L := L) true 2 [Slice.box 1 x] 2)
    (h' : Valid (L := L) true 2
      [Slice.cap 1, Slice.cap 2, Slice.box 3 x, Slice.cup 3, Slice.cup 2] 2) :
    TangleB.ofWord [Slice.box 1 x] h =
      TangleB.ofWord [Slice.cap 1, Slice.cap 2, Slice.box 3 x, Slice.cup 3, Slice.cup 2] h' :=
  Quot.sound ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inr ⟨1, 1, x, trivial, rfl, Or.inl rfl⟩)⟩

/-- A product of two tangles with two strings: a box above a pair of turn-backs and a second
box. -/
theorem box_mul (q r : L 2) (h : Valid (L := L) false 2 [Slice.box 0 q] 2)
    (h' : Valid (L := L) false 2 [Slice.cup 0, Slice.cap 0, Slice.box 0 r] 2)
    (h'' : Valid (L := L) false 2 [Slice.box 0 q, Slice.cup 0, Slice.cap 0, Slice.box 0 r] 2) :
    TangleB.ofWord [Slice.box 0 q] h * TangleB.ofWord [Slice.cup 0, Slice.cap 0, Slice.box 0 r] h' =
      TangleB.ofWord [Slice.box 0 q, Slice.cup 0, Slice.cap 0, Slice.box 0 r] h'' :=
  rfl

/-- A box with one string above and below is isotopic to itself after a full turn. -/
theorem full_turn (x : L 1) (h : Valid (L := L) false 1 [Slice.box 0 x] 1)
    (h' : Valid (L := L) false 1
      [Slice.cap 0, Slice.cap 1, Slice.box 2 x, Slice.cup 2, Slice.cup 1] 1) :
    TangleB.ofWord [Slice.box 0 x] h =
      TangleB.ofWord [Slice.cap 0, Slice.cap 1, Slice.box 2 x, Slice.cup 2, Slice.cup 1] h' :=
  Quot.sound ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inr ⟨0, 1, x, trivial, rfl, Or.inl rfl⟩)⟩

/-- A box with one string above and below is isotopic to itself after a full turn the other
way. -/
theorem full_turn_back (x : L 1) (h : Valid (L := L) false 1 [Slice.box 0 x] 1)
    (h' : Valid (L := L) false 1
      [Slice.cap 1, Slice.cap 2, Slice.box 2 x, Slice.cup 1, Slice.cup 0] 1) :
    TangleB.ofWord [Slice.box 0 x] h =
      TangleB.ofWord [Slice.cap 1, Slice.cap 2, Slice.box 2 x, Slice.cup 1, Slice.cup 0] h' :=
  Quot.sound ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inr ⟨0, 1, x, trivial, rfl, Or.inr rfl⟩)⟩

/-- A box with two strings above and below is isotopic to itself after a full turn: its four
strings are led once around it. -/
theorem full_turn_two (x : L 2) (h : Valid (L := L) false 2 [Slice.box 0 x] 2)
    (h' : Valid (L := L) false 2
      [Slice.cap 0, Slice.cap 1, Slice.cap 2, Slice.cap 3, Slice.box 4 x,
        Slice.cup 5, Slice.cup 4, Slice.cup 3, Slice.cup 2] 2) :
    TangleB.ofWord [Slice.box 0 x] h =
      TangleB.ofWord [Slice.cap 0, Slice.cap 1, Slice.cap 2, Slice.cap 3, Slice.box 4 x,
        Slice.cup 5, Slice.cup 4, Slice.cup 3, Slice.cup 2] h' :=
  Quot.sound ⟨[], [], _, _, rfl, rfl, Or.inr (Or.inr ⟨0, 2, x, trivial, rfl, Or.inl rfl⟩)⟩

/-- The product of tangles is given by putting one list of slices above the other. -/
theorem ofWord_mul {s : Bool} {k : ℕ} (w w' : List (Slice L)) (h : Valid s k w k)
    (h' : Valid s k w' k) :
    TangleB.ofWord w h * TangleB.ofWord w' h' = TangleB.ofWord (w ++ w') (h.append h') :=
  rfl

/-- Every tangle is the class of a list of slices that fits. -/
theorem exists_ofWord {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    ∃ (w : List (Slice L)) (h : Valid s a w b), T = TangleB.ofWord w h := by
  obtain ⟨w, h⟩ := T
  exact ⟨w, h, rfl⟩

/-- The slices of a closed network with a box of each of the sizes three, one and two, the
three boxes side by side below four caps and above four cups; `swap` tells whether the box
with two strings is higher than the box with one string. -/
def network (swap : Bool) : List (Slice fun _ => Unit) :=
  [Slice.cap 0, Slice.cap 2, Slice.cap 4, Slice.cap 6, Slice.box 0 (k := 3) ()] ++
    (if swap then [Slice.box 6 (k := 2) (), Slice.box 4 (k := 1) ()]
      else [Slice.box 4 (k := 1) (), Slice.box 6 (k := 2) ()]) ++
    [Slice.cup 0, Slice.cup 0, Slice.cup 0, Slice.cup 0]

/-- A closed network with a box of each of the sizes three, one and two: both lists of slices
fit, and the boxes with one and with two strings may exchange heights. -/
theorem network_exchange :
    ∃ (h : Valid false 0 (network false) 0) (h' : Valid false 0 (network true) 0),
      TangleB.ofWord (network false) h = TangleB.ofWord (network true) h' :=
  ⟨by decide, by decide, Quot.sound
    ⟨[Slice.cap 0, Slice.cap 2, Slice.cap 4, Slice.cap 6, Slice.box 0 (k := 3) ()],
      [Slice.cup 0, Slice.cup 0, Slice.cup 0, Slice.cup 0], _, _, rfl, rfl,
      Or.inr (Or.inl ⟨Slice.box 4 (k := 1) (), Sum.inr ⟨2, ()⟩, 1, rfl, rfl⟩)⟩⟩

/-- The numbers of end points on the two edges of a list of slices that fits have the same
parity. -/
theorem valid_parity {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    a % 2 = b % 2 := by
  induction w generalizing a with
  | nil =>
    have e : a = b := h
    rw [e]
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    rw [← ih hw]
    rcases g with ⟨i, (_ | _) | x⟩
    · have h2 : i + 2 ≤ a := hg
      show a % 2 = (a - 2 + 0) % 2
      omega
    · show a % 2 = (a - 0 + 2) % 2
      omega
    · have hx : i + x.1 ≤ a := hg.1
      show a % 2 = (a - x.1 + x.1) % 2
      rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) hx)]

/-- There is no tangle whose numbers of end points on the two edges differ in parity. -/
theorem isEmpty_of_parity (s : Bool) {a b : ℕ} (h : a % 2 ≠ b % 2) : IsEmpty (TangleB L s a b) :=
  ⟨fun T => by
    obtain ⟨w, hw⟩ := T
    exact h (valid_parity hw)⟩

/-! ### Isotopy moves keep a list of slices fitting -/

theorem shade_add_two (s : Bool) (n : ℕ) : shade s (n + 2) = shade s n := by
  show (!(!shade s n)) = shade s n
  simp

theorem shade_add_two_add (s : Bool) (p d : ℕ) : shade s (p + 2 + d) = shade s (p + d) := by
  rw [Nat.add_right_comm, shade_add_two]

theorem shade_add_double (s : Bool) (n k : ℕ) : shade s (n + (k + k)) = shade s n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : n + (k + 1 + (k + 1)) = n + (k + k) + 2 := by omega
    rw [e, shade_add_two, ih]

/-- A zigzag fits between two rows with the same number of end points. -/
theorem snake_valid {s : Bool} {c c' : ℕ} {l : List (Slice L)} (h : Snake l)
    (hl : Valid s c l c') : c = c' := by
  obtain ⟨i, rfl | rfl⟩ := h
  · have h' : i ≤ c ∧ (i + 1 + 2 ≤ c - 0 + 2 ∧ c - 0 + 2 - 2 + 0 = c') := hl
    omega
  · have h' : i + 1 ≤ c ∧ (i + 2 ≤ c - 0 + 2 ∧ c - 0 + 2 - 2 + 0 = c') := hl
    omega

/-- After two distant slices have exchanged heights the list still fits. -/
theorem exchange_valid {s : Bool} {c c' : ℕ} {l l' : List (Slice L)} (h : Exchange l l')
    (hl : Valid s c l c') : Valid s c l' c' := by
  obtain ⟨g, t, d, rfl, rfl⟩ := h
  rcases g with ⟨p, (_ | _) | x⟩ <;> rcases t with (_ | _) | y <;>
    simp only [Valid, Slice.Fits, Slice.top, Slice.bot, Slice.pos, shade_add_two_add,
      Nat.add_zero] at hl ⊢
  all_goals
    refine ?_
    repeat' constructor
    all_goals first | omega | simp_all

theorem valid_caps_at (s : Bool) {c j : ℕ} (hj : j ≤ c) (n : ℕ) :
    Valid (L := L) s c ((List.range n).map fun t => Slice.cap (j + t)) (c + (n + n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    refine ih.append ⟨?_, ?_⟩
    · show j + n ≤ c + (n + n)
      omega
    · show c + (n + n) - 0 + 2 = c + (n + 1 + (n + 1))
      omega

theorem valid_cups_at (s : Bool) {c j : ℕ} (hj : j ≤ c) (n : ℕ) :
    Valid (L := L) s (c + (n + n)) ((List.range n).reverse.map fun t => Slice.cup (j + t)) c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.map_append]
    refine Valid.append (b := c + (n + n)) ⟨?_, ?_⟩ ih
    · show j + n + 2 ≤ c + (n + 1 + (n + 1))
      omega
    · show c + (n + 1 + (n + 1)) - 2 + 0 = c + (n + n)
      omega

/-- A box that has made a full turn, in either direction, fits where the box fits. -/
theorem rotation_valid {p : Sigma L → Prop} {s : Bool} {c c' : ℕ} {l l' : List (Slice L)}
    (h : Rotation p l l') (hl : Valid s c l c') : Valid s c l' c' := by
  obtain ⟨i, k, x, -, rfl, rfl | rfl⟩ := h
  all_goals
    have h' : (i + k ≤ c ∧ shade s i = false) ∧ c - k + k = c' := hl
    obtain ⟨⟨hik, hs⟩, rfl⟩ := h'
    have e : c - k + k = c := by omega
    rw [e]
  · refine (valid_caps_at s (j := i) (by omega) (k + k)).append
      ⟨⟨?_, (shade_add_double s i k).trans hs⟩, ?_⟩
    · show i + (k + k) + k ≤ c + (k + k + (k + k))
      omega
    · have e' : c + (k + k + (k + k)) - k + k = c + (k + k + (k + k)) := by omega
      show Valid s (c + (k + k + (k + k)) - k + k) _ c
      rw [e']
      exact valid_cups_at s (j := i + k) (by omega) (k + k)
  · refine (valid_caps_at s (j := i + k) (by omega) (k + k)).append
      ⟨⟨?_, (shade_add_double s i k).trans hs⟩, ?_⟩
    · show i + (k + k) + k ≤ c + (k + k + (k + k))
      omega
    · have e' : c + (k + k + (k + k)) - k + k = c + (k + k + (k + k)) := by omega
      show Valid s (c + (k + k + (k + k)) - k + k) _ c
      rw [e']
      exact valid_cups_at s (j := i) (by omega) (k + k)

/-- An isotopy move turns a list of slices that fits into one that fits between the same rows
of end points. -/
theorem step_valid {p : Sigma L → Prop} {s : Bool} {a b : ℕ} {w w' : List (Slice L)}
    (h : Step p w w') (hw : Valid s a w b) : Valid s a w' b := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  refine hw.context fun c c' hl => ?_
  rcases h with ⟨hs, rfl⟩ | he | hr
  · exact snake_valid hs hl
  · exact exchange_valid he hl
  · exact rotation_valid hr hl

/-- An isotopy move on a list of slices that fits leads to a list that fits, and the two lists
give the same tangle. -/
theorem step_ofWord {s : Bool} {a b : ℕ} {w w' : List (Slice L)}
    (hs : Step (fun _ => True) w w') (h : Valid s a w b) :
    ∃ h' : Valid s a w' b, TangleB.ofWord w h = TangleB.ofWord w' h' :=
  ⟨step_valid hs h, Quot.sound hs⟩

/-! ### The tensor evaluation is an isotopy invariant -/

section Eval

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I]

/-- A list of slices that fits is well formed once the shadings are forgotten. -/
theorem wf_of_valid {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    Wf a w b := by
  induction w generalizing a with
  | nil => exact h
  | cons g w ih =>
    obtain ⟨i, (_ | _) | x⟩ := g
    · exact ⟨h.1, ih h.2⟩
    · exact ⟨h.1, ih h.2⟩
    · exact ⟨h.1.1, ih h.2⟩

/-- An isotopy move does not change the tensor contraction of a list of slices: the operator
on the words on the bottom end points, for any matrices put on the boxes. -/
theorem wordOp_eq_of_step (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {s : Bool}
    {a b : ℕ} {w w' : List (Slice L)} {p : Sigma L → Prop} (h : Step p w w')
    (hw : Valid s a w b) {x : W K I} (hx : x ∈ Deg K I b) : wordOp τ w x = wordOp τ w' x := by
  obtain ⟨u, v, l, l', rfl, rfl, ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ |
    ⟨i, k, y, -, rfl, rfl | rfl⟩⟩ := h
  · exact wordOp_snake_left_mid τ u v i (wf_of_valid hw) hx
  · exact wordOp_snake_right_mid τ u v i (wf_of_valid hw) hx
  · obtain ⟨i, (_ | _) | y⟩ := g <;>
      exact LinearMap.congr_fun (wordOp_exchange_mid τ u v _ t d) x
  · exact LinearMap.congr_fun (wordOp_rotation_mid τ u v i y) x
  · exact wordOp_rotation'_mid τ u v i y (wf_of_valid hw) hx

/-- The tensor evaluation of a tangle: the matrix, between the colourings of its bottom and of
its top end points, of the tensor contraction of any of its lists of slices. -/
noncomputable def eval (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {s : Bool} {a b : ℕ} :
    TangleB L s a b → Matrix (Fin a → I) (Fin b → I) K :=
  Quot.lift (fun w => toMat a b (wordOp τ w.1)) fun w _ h =>
    toMat_congr fun _ hx => wordOp_eq_of_step τ h w.2 hx

/-- Stacking tangles multiplies their evaluations. -/
theorem eval_mul (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {s : Bool} {k : ℕ}
    (T T' : TangleB L s k k) : eval τ (T * T') = eval τ T * eval τ T' := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨w', hw'⟩ := T'
  exact toMat_wordOp_append τ k w (wf_of_valid hw')

/-- The empty tangle evaluates to the identity matrix. -/
theorem eval_one (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K) {s : Bool} (k : ℕ) :
    eval τ (1 : TangleB L s k k) = 1 :=
  toMat_id k

end Eval

/-! ### Tangles that are not isotopic -/

/-- A closed loop is not isotopic to the empty tangle. -/
theorem loop_ne_one (h : Valid (L := L) false 0 [Slice.cap 0, Slice.cup 0] 0) :
    TangleB.ofWord [Slice.cap 0, Slice.cup 0] h ≠ 1 := by
  intro e
  have e' := congrArg (eval (K := ℤ) (I := Bool) fun _ _ => 0) e
  have e'' := congrFun (congrFun e' Fin.elim0) Fin.elim0
  change cf (List.ofFn Fin.elim0)
    (wordOp (K := ℤ) (I := Bool) (fun _ _ => 0) [(0, Sum.inl true), (0, Sum.inl false)]
      (wd (List.ofFn Fin.elim0))) = cf (List.ofFn Fin.elim0) (wd (List.ofFn Fin.elim0)) at e''
  rw [wordOp_loop _ 0 (Nat.zero_le 0) (wd_mem_Deg' (by simp)), cf_smul, cf_wd_ofFn] at e''
  simp at e''

/-- A box with two strings above and below is not isotopic to itself turned upside down, its
strings led half way around it: the first string of the box would no longer be the first. -/
theorem box_ne_half_turn :
    ∃ (h : Valid (L := fun _ => Unit) false 2 [Slice.box 0 (k := 2) ()] 2)
      (h' : Valid (L := fun _ => Unit) false 2
        [Slice.cap 0, Slice.cap 1, Slice.box 2 (k := 2) (), Slice.cup 3, Slice.cup 2] 2),
      TangleB.ofWord _ h ≠ TangleB.ofWord _ h' := by
  refine ⟨by decide, by decide, fun e => ?_⟩
  let τ : ∀ k, Unit → Matrix (Fin k → Bool) (Fin k → Bool) ℤ := fun k _ =>
    Matrix.of fun α β => if (∀ i, α i = true) ∧ ∀ i, β i = false then 1 else 0
  have e' := congrFun (congrFun (congrArg (eval τ) e) fun _ => true) fun _ => false
  change cf (List.ofFn fun _ : Fin 2 => true)
      (wordOp τ [(0, Sum.inr ⟨2, ()⟩)] (wd (List.ofFn fun _ : Fin 2 => false))) =
    cf (List.ofFn fun _ : Fin 2 => true)
      (wordOp τ [(0, Sum.inl true), (1, Sum.inl true), (2, Sum.inr ⟨2, ()⟩), (3, Sum.inl false),
        (2, Sum.inl false)] (wd (List.ofFn fun _ : Fin 2 => false))) at e'
  have key : ∀ (c d : Bool) (γ : Fin 2 → Bool), sliceOp τ (1, Sum.inl true)
      (τ 2 () γ ![c, d] • wd ([false, false] ++ List.ofFn γ ++ [d, c])) = 0 := by
    intro c d γ
    rw [map_smul]
    have hw : [false, false] ++ List.ofFn γ ++ [d, c] = [false] ++ [false, γ 0] ++ [γ 1, d, c] := by
      simp [List.ofFn_succ]
    rw [hw, sliceOp_cap_wd τ (i := 1) (u := [false]) rfl]
    by_cases h0 : γ 0 = true
    · rw [if_neg (by rw [h0]; decide), smul_zero]
    · have hτ : τ 2 () γ ![c, d] = 0 := by
        show (if (∀ i, γ i = true) ∧ ∀ i, ![c, d] i = false then (1 : ℤ) else 0) = 0
        rw [if_neg fun h => h0 (h.1 0)]
      rw [hτ, zero_smul]
  have hzero : wordOp τ [(0, Sum.inl true), (1, Sum.inl true), (2, Sum.inr ⟨2, ()⟩),
      (3, Sum.inl false), (2, Sum.inl false)] (wd (List.ofFn fun _ : Fin 2 => false)) = 0 := by
    have hF : (List.ofFn fun _ : Fin 2 => false) = [false, false] ++ [] := by simp [List.ofFn_succ]
    rw [hF]
    simp only [wordOp_cons, wordOp_nil, LinearMap.comp_apply, LinearMap.id_apply]
    rw [sliceOp_cup_wd τ (i := 2) (u := [false, false]) rfl, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    have h₂ : [false, false] ++ [c, c] ++ [] = [false, false, c] ++ [c] := by simp
    rw [h₂, sliceOp_cup_wd τ (i := 3) (u := [false, false, c]) rfl, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    have h₃ : [false, false, c] ++ [d, d] ++ [c] = [false, false] ++ List.ofFn ![c, d] ++ [d, c] := by
      simp [List.ofFn_succ]
    rw [h₃, sliceOp_box_wd τ (i := 2) (u := [false, false]) rfl, map_sum, map_sum]
    refine Finset.sum_eq_zero fun γ _ => ?_
    rw [key, map_zero]
  have hone : wordOp τ [(0, Sum.inr ⟨2, ()⟩)] (wd (List.ofFn fun _ : Fin 2 => false)) =
      ∑ γ : Fin 2 → Bool, τ 2 () γ (fun _ => false) • wd (List.ofFn γ) := by
    have h₁ : (List.ofFn fun _ : Fin 2 => false) = [] ++ List.ofFn (fun _ : Fin 2 => false) ++ [] := by
      simp
    rw [h₁, wordOp_cons, wordOp_nil, LinearMap.comp_id, sliceOp_box_wd τ (i := 0) (u := []) rfl]
    simp
  rw [hzero, hone, cf_zero, cf_sum, Finset.sum_eq_single fun _ => true] at e'
  · rw [cf_smul, cf_wd_ofFn, if_pos rfl] at e'
    have hτ : τ 2 () (fun _ => true) (fun _ => false) = 1 := by
      show (if (∀ _ : Fin 2, true = true) ∧ ∀ _ : Fin 2, false = false then (1 : ℤ) else 0) = 1
      rw [if_pos ⟨fun _ => rfl, fun _ => rfl⟩]
    rw [hτ] at e'
    exact absurd e' (by decide)
  · intro γ _ hγ
    rw [cf_smul, cf_wd_ofFn, if_neg fun h => hγ h.symm, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### The tangles of the box with `k` end points on each edge and unshaded left side -/

/-- With unshaded far left region, the shaded regions are those after an odd number of
strings. -/
theorem shade_false_eq_decide (i : ℕ) : shade false i = decide (i % 2 = 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show (!shade false i) = _
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have h' : (i + 1) % 2 = 1 := by omega
      simp [h, h']
    · have h' : (i + 1) % 2 = 0 := by omega
      simp [h, h']

/-- In a rectangle with `k` end points on each edge and unshaded far left region a box with
`j` strings fits exactly after an even number of strings: the region at its first corner is
then unshaded, as is the one at the first corner of the rectangle. -/
theorem exists_box_standard_iff {j : ℕ} (x : L j) (i k : ℕ) :
    (∃ (T : TangleB L false k k) (h : Valid false k [Slice.box i x] k),
        T = TangleB.ofWord [Slice.box i x] h) ↔ i + j ≤ k ∧ Even i := by
  rw [exists_ofWord_box_iff, shade_false_eq_decide]
  simp [Nat.even_iff]

/-- The slice of a valid list that holds a box has an even number of strings on its left when
the far left region is unshaded. -/
theorem even_of_mem_box {a b : ℕ} {w : List (Slice L)} (h : Valid false a w b) {i j : ℕ} {x : L j}
    (hx : Slice.box i x ∈ w) : Even i := by
  induction w generalizing a with
  | nil => simp at hx
  | cons g w ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · have h1 : shade false i = false := h.1.2
      rw [shade_false_eq_decide] at h1
      simpa [Nat.even_iff] using h1
    · exact ih h.2 hx

/-- A box without strings does not fit inside a loop of a rectangle without end points whose
outer region is unshaded, but fits beside the loop. -/
theorem zero_box_position (x : L 0) :
    ¬ Valid false 0 [Slice.cap 0, Slice.box 1 x, Slice.cup 0] 0 ∧
      Valid false 0 [Slice.cap 0, Slice.box 2 x, Slice.cup 0] 0 := by
  refine ⟨fun h => ?_, ⟨Nat.le_refl 0, ⟨Nat.le_refl 2, rfl⟩, Nat.le_refl 2, rfl⟩⟩
  exact Bool.noConfusion h.2.1.2

/-! ### An invariant of the shading -/

/-- The contribution of a slice to the count of turning points: a cap counts one if the region
on its left is unshaded, and a cup counts minus one if the region on its left is shaded. -/
def turnWeight (s : Bool) : Slice L → ℤ
  | (i, Sum.inl true) => if shade s i then 0 else 1
  | (i, Sum.inl false) => if shade s i then -1 else 0
  | (_, Sum.inr _) => 0

/-- The count of turning points of a list of slices, weighted by the shading. -/
def turnCount (s : Bool) (w : List (Slice L)) : ℤ :=
  (w.map (turnWeight s)).sum

theorem turnCount_append (s : Bool) (w w' : List (Slice L)) :
    turnCount s (w ++ w') = turnCount s w + turnCount s w' := by
  simp [turnCount]

theorem shade_succ (s : Bool) (i : ℕ) : shade s (i + 1) = !shade s i :=
  rfl

theorem turnWeight_shift (s : Bool) (t : Bool ⊕ Sigma L) {i i' : ℕ}
    (h : shade s i = shade s i') : turnWeight s (i, t) = turnWeight s (i', t) := by
  rcases t with (_ | _) | x <;> simp [turnWeight, h]

/-- `2 n` caps at consecutive places count `n`, half of them being in a shaded region. -/
theorem turnCount_caps (s : Bool) (j n : ℕ) :
    turnCount (L := L) s ((List.range (n + n)).map fun t => Slice.cap (j + t)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + (n + 1) = n + n + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.map_append, List.map_append, turnCount_append, turnCount_append, ih]
    rcases h : shade s (j + (n + n)) <;>
      simp [turnCount, turnWeight, Slice.cap, ← Nat.add_assoc j (n + n) 1, shade_succ, h]

/-- `2 n` cups at consecutive places count minus `n`. -/
theorem turnCount_cups (s : Bool) (j n : ℕ) :
    turnCount (L := L) s ((List.range (n + n)).reverse.map fun t => Slice.cup (j + t)) = -n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n + 1 + (n + 1) = n + n + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.reverse_append, List.reverse_append, List.map_append, List.map_append,
      turnCount_append, turnCount_append, ih]
    rcases h : shade s (j + (n + n)) <;>
      simp [turnCount, turnWeight, Slice.cup, ← Nat.add_assoc j (n + n) 1, shade_succ, h]

/-- An isotopy move does not change the count of turning points. -/
theorem turnCount_eq_of_step {p : Sigma L → Prop} (s : Bool) {w w' : List (Slice L)}
    (h : Step p w w') : turnCount s w = turnCount s w' := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  simp only [turnCount_append]
  suffices e : turnCount s l = turnCount s l' by rw [e]
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, -, rfl, rfl | rfl⟩
  · rcases h : shade s i <;> simp [turnCount, turnWeight, Slice.cap, Slice.cup, shade_succ, h]
  · rcases h : shade s i <;> simp [turnCount, turnWeight, Slice.cap, Slice.cup, shade_succ, h]
  · have e : shade s (g.pos + g.bot + d) = shade s (g.pos + g.top + d) := by
      rcases g with ⟨q, (_ | _) | y⟩ <;>
        simp [Slice.pos, Slice.bot, Slice.top, shade_add_two_add]
    simp only [turnCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      turnWeight_shift s t e]
    exact add_comm _ _
  all_goals
    rw [turnCount_append]
    conv_rhs =>
      arg 2
      rw [← List.singleton_append, turnCount_append, turnCount_cups]
    rw [turnCount_caps]
    simp [turnCount, turnWeight, Slice.box]

/-- The count of turning points of a tangle. -/
def turns {s : Bool} {a b : ℕ} : TangleB L s a b → ℤ :=
  Quot.lift (fun w => turnCount s w.1) fun _ _ h => turnCount_eq_of_step s h

/-- Stacking adds the counts. -/
theorem turns_mul {s : Bool} {k : ℕ} (T T' : TangleB L s k k) :
    turns (T * T') = turns T + turns T' := by
  obtain ⟨w, hw⟩ := T
  obtain ⟨w', hw'⟩ := T'
  exact turnCount_append s w w'

theorem turns_pow {s : Bool} {k : ℕ} (T : TangleB L s k k) (n : ℕ) :
    turns (T ^ n) = n * turns T := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih => rw [pow_succ, turns_mul, ih, Nat.cast_succ, add_mul, one_mul]

/-- A loop on the left of a string is not isotopic to a loop on its right: the regions that
contain the two loops differ in shading. -/
theorem loop_left_ne_loop_right (h : Valid (L := L) false 1 [Slice.cap 0, Slice.cup 0] 1)
    (h' : Valid (L := L) false 1 [Slice.cap 1, Slice.cup 1] 1) :
    TangleB.ofWord [Slice.cap 0, Slice.cup 0] h ≠ TangleB.ofWord [Slice.cap 1, Slice.cup 1] h' := by
  intro e
  have e' : (1 + (0 + 0) : ℤ) = 0 + (-1 + 0) := congrArg turns e
  omega

/-- Two nested loops are not isotopic to two loops side by side. -/
theorem nested_ne_side_by_side
    (h : Valid (L := L) false 0 [Slice.cap 0, Slice.cap 1, Slice.cup 1, Slice.cup 0] 0)
    (h' : Valid (L := L) false 0 [Slice.cap 0, Slice.cup 0, Slice.cap 0, Slice.cup 0] 0) :
    TangleB.ofWord [Slice.cap 0, Slice.cap 1, Slice.cup 1, Slice.cup 0] h ≠
      TangleB.ofWord [Slice.cap 0, Slice.cup 0, Slice.cap 0, Slice.cup 0] h' := by
  intro e
  have e' : (1 + (0 + (-1 + (0 + 0))) : ℤ) = 1 + (0 + (1 + (0 + 0))) := congrArg turns e
  omega

/-- The turn-back with two end points on each edge is not isotopic to two straight strings:
isotopies fix the boundary. -/
theorem turn_back_ne_one (h : Valid (L := L) false 2 [Slice.cup 0, Slice.cap 0] 2) :
    TangleB.ofWord [Slice.cup 0, Slice.cap 0] h ≠ 1 := by
  intro e
  have e' : (0 + (1 + 0) : ℤ) = 0 := congrArg turns e
  omega

/-- Different numbers of loops side by side are different tangles, so the rectangle without
end points carries infinitely many tangles. -/
theorem loop_pow_injective (h : Valid (L := L) false 0 [Slice.cap 0, Slice.cup 0] 0) :
    Function.Injective fun n : ℕ => TangleB.ofWord [Slice.cap 0, Slice.cup 0] h ^ n := by
  intro m n e
  have e' := congrArg turns e
  simp only [turns_pow] at e'
  have e1 : turns (TangleB.ofWord [Slice.cap 0, Slice.cup 0] h) = 1 := rfl
  rw [e1, mul_one, mul_one] at e'
  exact Nat.cast_injective e'

/-! ### The labels of the boxes -/

/-- The labels of the boxes in a list of slices. -/
def labels (w : List (Slice L)) : List (Sigma L) :=
  w.filterMap fun g => g.2.getRight?

/-- An isotopy move only permutes the labels of the boxes. -/
theorem labels_perm_of_step {p : Sigma L → Prop} {w w' : List (Slice L)} (h : Step p w w') :
    (labels w).Perm (labels w') := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  simp only [labels, List.filterMap_append]
  refine ((List.Perm.append_left _ ?_).append_right _)
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, -, rfl, rfl | rfl⟩
  · exact List.Perm.refl _
  · exact List.Perm.refl _
  · rcases g with ⟨q, c | y⟩ <;> rcases t with c' | y' <;>
      simp [List.filterMap_cons, List.Perm.swap]
  all_goals
    simp [Slice.box, Slice.cap, Slice.cup, List.filterMap_map, Function.comp_def]

/-- Boxes with different labels are different tangles. -/
theorem box_injective {k : ℕ} {x y : L k} (h : Valid false k [Slice.box 0 x] k)
    (h' : Valid false k [Slice.box 0 y] k)
    (e : TangleB.ofWord [Slice.box 0 x] h = TangleB.ofWord [Slice.box 0 y] h') : x = y := by
  have e' := congrArg (Quot.lift
    (fun w : { w : List (Slice L) // Valid false k w k } => (labels w.1 : Multiset (Sigma L)))
    fun _ _ hs => Multiset.coe_eq_coe.2 (labels_perm_of_step hs)) e
  simpa [TangleB.ofWord, labels, Slice.box] using e'

/-! ### End points led around the sides of the rectangle -/

section Bend

variable {s : Bool} {a b : ℕ}

/-- The tangle with one more straight string on the right of all others, given by the same list
of slices; distinct tangles stay distinct, since isotopies fix the boundary. -/
theorem ofWord_succ_injective {w w' : List (Slice L)} (h : Valid s a w b) (h' : Valid s a w' b)
    (hs : Valid s (a + 1) w (b + 1)) (hs' : Valid s (a + 1) w' (b + 1))
    (e : TangleB.ofWord w hs = TangleB.ofWord w' hs') :
    TangleB.ofWord w h = TangleB.ofWord w' h' :=
  TangleB.addStrand_injective e

/-- The tangle with its last end point on the top edge led around the right side of the
rectangle to the bottom edge, where it becomes the last end point: a cap at the far right is put
above the slices. -/
def bendDown : TangleB L s (a + 1) b → TangleB L s a (b + 1) :=
  Quot.map (fun w => ⟨Slice.cap a :: w.1, Nat.le_refl a, w.2.add_right 1⟩)
    fun _ _ h => h.append_left [_]

/-- The tangle with its last end point on the bottom edge led around the right side of the
rectangle to the top edge, where it becomes the last end point: a cup at the far right is put
below the slices. -/
def bendUp : TangleB L s a (b + 1) → TangleB L s (a + 1) b :=
  Quot.map (fun w => ⟨w.1 ++ [Slice.cup b],
      (w.2.add_right 1).append ⟨Nat.le_refl (b + 2), rfl⟩⟩)
    fun _ _ h => h.append_right _

/-- Leading the last top end point around the right side and back gives the tangle back. -/
theorem bendUp_bendDown (T : TangleB L s (a + 1) b) : bendUp (bendDown T) = T := by
  obtain ⟨w, hw⟩ := T
  have h := IsotopicB.cap_append_cup hw
  exact h.ofWord_eq ((IsotopicB.valid_iff h).2 hw) hw

/-- Leading the last bottom end point around the right side and back gives the tangle back. -/
theorem bendDown_bendUp (T : TangleB L s a (b + 1)) : bendDown (bendUp T) = T := by
  obtain ⟨w, hw⟩ := T
  have h := IsotopicB.cap_append_cup_last hw
  exact h.ofWord_eq ((IsotopicB.valid_iff h).2 hw) hw

/-- Leading the last top end point around the right side is a bijection between the tangles
with `a + 1` end points above and `b` below and those with `a` above and `b + 1` below. -/
theorem bendDown_bijective :
    Function.Bijective (bendDown : TangleB L s (a + 1) b → TangleB L s a (b + 1)) :=
  ⟨Function.LeftInverse.injective bendUp_bendDown,
    Function.RightInverse.surjective bendDown_bendUp⟩

/-- The tangle with its first end point on the top edge led around the left side of the
rectangle to the bottom edge, where it becomes the first end point: a cap at the far left is
put above the slices, which move one string to the right.  The far left region is now the one
that was on the right of that end point, so its shading changes. -/
def turnDown : TangleB L s (a + 1) b → TangleB L (!s) a (b + 1) :=
  Quot.map (fun w => ⟨Slice.cap 0 :: w.1.map (Slice.shift 1), Nat.zero_le a, w.2.shift_left 1⟩)
    fun _ _ h => (h.map_shift 1).append_left [_]

theorem valid_turnUp {w : List (Slice L)} (h : Valid (!s) a w (b + 1)) :
    Valid s (a + 1) (w.map (Slice.shift 1) ++ [Slice.cup 0]) b := by
  have h' := h.shift_left 1
  rw [show shade (!s) 1 = s from Bool.not_not s] at h'
  exact h'.append ⟨Nat.le_add_left 2 b, rfl⟩

/-- The tangle with its first end point on the bottom edge led around the left side of the
rectangle to the top edge, where it becomes the first end point: the slices move one string to
the right and a cup at the far left is put below them.  The shading of the far left region
changes. -/
def turnUp : TangleB L (!s) a (b + 1) → TangleB L s (a + 1) b :=
  Quot.map (fun w => ⟨w.1.map (Slice.shift 1) ++ [Slice.cup 0], valid_turnUp w.2⟩)
    fun _ _ h => (h.map_shift 1).append_right _

/-- Leading the first top end point around the left side and back gives the tangle back. -/
theorem turnUp_turnDown (T : TangleB L s (a + 1) b) : turnUp (turnDown T) = T := by
  obtain ⟨w, hw⟩ := T
  have h := IsotopicB.cap_shift_cup hw
  exact h.ofWord_eq ((IsotopicB.valid_iff h).2 hw) hw

/-- Leading the first bottom end point around the left side and back gives the tangle back. -/
theorem turnDown_turnUp (T : TangleB L (!s) a (b + 1)) : turnDown (turnUp T) = T := by
  obtain ⟨w, hw⟩ := T
  have h := IsotopicB.cap_shift_cup_first hw
  exact h.ofWord_eq ((IsotopicB.valid_iff h).2 hw) hw

/-- Leading the first top end point around the left side is a bijection between the tangles
with `a + 1` end points above and `b` below and those with `a` above, `b + 1` below and the
other shading of the far left region. -/
theorem turnDown_bijective :
    Function.Bijective (turnDown : TangleB L s (a + 1) b → TangleB L (!s) a (b + 1)) :=
  ⟨Function.LeftInverse.injective turnUp_turnDown,
    Function.RightInverse.surjective turnDown_turnUp⟩

/-- Tangles with `d` more end points above correspond to tangles with `d` more end points
below, by leading the last `d` top end points around the right side. -/
theorem nonempty_equiv_add (s : Bool) (d a b : ℕ) :
    Nonempty (TangleB L s (a + d) b ≃ TangleB L s a (b + d)) := by
  induction d generalizing b with
  | zero => exact ⟨Equiv.refl _⟩
  | succ d ih =>
    obtain ⟨f⟩ := ih (b + 1)
    rw [show b + 1 + d = b + (d + 1) by omega] at f
    exact ⟨(Equiv.ofBijective _ bendDown_bijective).trans f⟩

/-- The tangles of a rectangle with `2 k` end points, however they are placed on its two edges,
correspond to the tangles with `k` end points on each edge, by leading end points around the
right side. -/
theorem nonempty_equiv_of_add_eq (s : Bool) {a b k : ℕ} (h : a + b = k + k) :
    Nonempty (TangleB L s a b ≃ TangleB L s k k) := by
  rcases Nat.le_total k a with hk | hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hb : k = b + d := by omega
    subst hb
    exact nonempty_equiv_add s d (b + d) b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hb : b = a + d + d := by omega
    subst hb
    obtain ⟨f⟩ := nonempty_equiv_add (L := L) s d a (a + d)
    exact ⟨f.symm⟩

/-- The tangles of a rectangle with `2 k` end points and a shaded far left region, for `k`
positive, correspond to the tangles with `k` end points on each edge and an unshaded far left
region: an end point is led around the left side, and then end points around the right
side. -/
theorem nonempty_equiv_unshaded {a b k : ℕ} (h : a + b = k + k) (hk : 0 < k) :
    Nonempty (TangleB L true a b ≃ TangleB L false k k) := by
  cases a with
  | zero =>
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have f : TangleB L false (0 + 1) b ≃ TangleB L true 0 (b + 1) :=
      Equiv.ofBijective _ (turnDown_bijective (s := false))
    obtain ⟨g⟩ := nonempty_equiv_of_add_eq (L := L) false (a := 0 + 1) (b := b) (k := k)
      (by omega)
    exact ⟨f.symm.trans g⟩
  | succ a =>
    have f : TangleB L true (a + 1) b ≃ TangleB L false a (b + 1) :=
      Equiv.ofBijective _ (turnDown_bijective (s := true))
    obtain ⟨g⟩ := nonempty_equiv_of_add_eq (L := L) false (a := a) (b := b + 1) (k := k)
      (by omega)
    exact ⟨f.trans g⟩

end Bend

end TangleSanity

end PlanarAlgebraB
