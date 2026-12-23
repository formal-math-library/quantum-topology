/-
Named tangles and operations on tangles, after V. F. R. Jones, Planar algebras I.
-/
import Canon.PlanarAlgebra.Annular

/-!
# Operations on tangles

The tangles and the operations on tangles that the statements about planar algebras name: a
single box, the Temperley-Lieb generators, strings added on either side, strings closed on
either side, and the closures of all strings.

## Main definitions

* `PlanarAlgebraB.TangleB.addStrand`: one more straight string on the right.
* `PlanarAlgebraB.TangleB.box`: the tangle that is one labelled box.
* `PlanarAlgebraB.TangleB.jonesE`: a cup above a cap at two neighbouring strings.
* `PlanarAlgebraB.TangleB.closeRight`: the last string closed around the right.
* `PlanarAlgebraB.TangleB.capLeft`: the first string closed around the left, behind a new first
  string.
* `PlanarAlgebraB.TangleB.closure`: all strings closed around the right.
-/

universe u

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

theorem Slice.Fits.mono {s : Bool} {c c' : ℕ} {g : Slice L} (h : g.Fits s c) (hc : c ≤ c') :
    g.Fits s c' := by
  rcases g with ⟨p, (_ | _) | x⟩
  · exact Nat.le_trans h hc
  · exact Nat.le_trans h hc
  · exact ⟨Nat.le_trans h.1 hc, h.2⟩

/-- A list of slices stays valid when strings are added on its right. -/
theorem Valid.add_right {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) (r : ℕ) :
    Valid s (a + r) w (b + r) := by
  induction w generalizing a with
  | nil =>
    have h' : a = b := h
    subst h'
    rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    refine ⟨hg.mono (Nat.le_add_right a r), ?_⟩
    have htop := hg.pos_add_top_le
    have e : a + r - g.top + g.bot = a - g.top + g.bot + r := by omega
    rw [e]
    exact ih hw

theorem shade_shade (s : Bool) (i : ℕ) : shade (shade s i) i = s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    have e : shade (!shade s i) (i + 1) = !shade (!shade s i) i := rfl
    have e' : ∀ (b : Bool) (n : ℕ), shade (!b) n = !shade b n := by
      intro b n
      induction n with
      | zero => rfl
      | succ n ihn => exact congrArg (fun c => !c) ihn
    show shade (!shade s i) (i + 1) = s
    rw [e, e', ih, Bool.not_not]

/-- A list of slices moved `i` strings to the right is valid for the far left shading that gives
the old one after `i` strings. -/
theorem Valid.shift_left {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) (i : ℕ) :
    Valid (shade s i) (a + i) (w.map (Slice.shift i)) (b + i) := by
  have h' : Valid (shade (shade s i) i) a w b := by rw [shade_shade]; exact h
  have := h'.shift 0
  rw [Nat.add_zero, Nat.add_zero, Nat.add_comm i a, Nat.add_comm i b] at this
  exact this

theorem valid_shift_two {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) :
    Valid s (a + 2) (w.map (Slice.shift 2)) (b + 2) := by
  have := h.shift_left 2
  rw [show shade s 2 = s from shade_add_two s 0] at this
  exact this

theorem valid_caps (s : Bool) (n k : ℕ) :
    Valid (L := L) s n ((List.range k).map Slice.cap) (n + (k + k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append]
    refine ih.append ⟨?_, ?_⟩
    · show k ≤ n + (k + k)
      omega
    · show n + (k + k) - 0 + 2 = n + (k + 1 + (k + 1))
      omega

theorem valid_cups (s : Bool) (n k : ℕ) :
    Valid (L := L) s (n + (k + k)) ((List.range k).reverse.map Slice.cup) n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.map_append]
    refine Valid.append (b := n + (k + k)) ⟨?_, ?_⟩ ih
    · show k + 2 ≤ n + (k + 1 + (k + 1))
      omega
    · show n + (k + 1 + (k + 1)) - 2 + 0 = n + (k + k)
      omega

theorem valid_cup_cap (s : Bool) {k j : ℕ} (h : j + 2 ≤ k) :
    Valid (L := L) s k [Slice.cup j, Slice.cap j] k := by
  refine ⟨h, ?_, ?_⟩
  · show j ≤ k - 2 + 0
    omega
  · show k - 2 + 0 - 0 + 2 = k
    omega

namespace TangleB

variable {s : Bool} {a b k : ℕ}

/-- The tangle with one more string: a straight string from the top edge to the bottom edge is
added on the right of all the others. A list of slices for the tangle is a list of slices for
the new tangle, read on one more string.

See more: jones-planar-algebras-i p.16 -/
def addStrand : TangleB L s a b → TangleB L s (a + 1) (b + 1) :=
  Quot.map (fun w => ⟨w.1, w.2.add_right 1⟩) fun _ _ h => h

/-- The tangle with one more string, on the left of all others; the far left shading
changes. -/
def addStrandLeft : TangleB L s a b → TangleB L (!s) (a + 1) (b + 1) :=
  Quot.map (fun w => ⟨w.1.map (Slice.shift 1), w.2.shift_left 1⟩) fun _ _ h => h.map_shift 1

/-- The tangle with its first string closed around the left; the far left shading changes. -/
def closeLeft : TangleB L s (a + 1) (b + 1) → TangleB L (!s) a b :=
  Quot.map
    (fun w => ⟨Slice.cap 0 :: (w.1.map (Slice.shift 1) ++ [Slice.cup 0]),
      Nat.zero_le a, (w.2.shift_left 1).append ⟨Nat.le_add_left 2 b, rfl⟩⟩)
    fun _ _ h => ((h.map_shift 1).append_right _).append_left [_]

/-- The tangle with all its strings closed around the left. -/
def closureLeft (k : ℕ) : TangleB L s k k → TangleB L (shade s k) 0 0 :=
  Quot.map
    (fun w => ⟨(List.range k).map Slice.cap ++ (w.1.map (Slice.shift k) ++
        (List.range k).reverse.map Slice.cup),
      (valid_caps _ 0 k).append (((Nat.zero_add (k + k)).symm ▸ w.2.shift_left k).append
        (valid_cups _ 0 k))⟩)
    fun _ _ h => ((h.map_shift k).append_right _).append_left _

/-- The tangle made of one box labelled `x`, its strings running straight to the two edges.

See more: jones-planar-algebras-i p.18
Convention: the box has its first string at the far left, so the region on the left of the tangle is unshaded. -/
def box (x : L k) : TangleB L false k k :=
  ofWord [Slice.box 0 x] ⟨⟨Nat.le_of_eq (Nat.zero_add k), rfl⟩, by
    show k - k + k = k
    omega⟩

/-- The tangle `E i` on `k` strings: for `1 ≤ i` and `i < k` the strings `i` and `i + 1`,
counted from the left starting at one, are replaced by a cup at the top edge and a cap at the
bottom edge, the other strings being straight; for other `i` it is the identity tangle.

See more: jones-planar-algebras-i p.92 ; jones-planar-algebras-i p.28
Convention: the value outside the range 1 ≤ i < k is the identity tangle. -/
def jonesE (k i : ℕ) : TangleB L s k k :=
  if h : 1 ≤ i ∧ i + 1 ≤ k then
    ofWord [Slice.cup (i - 1), Slice.cap (i - 1)] (valid_cup_cap s (by omega))
  else 1

/-- The tangle with its last string closed around the right: its last end points on the top
and bottom edges are joined by a string that passes on the right of the tangle.

See more: jones-planar-algebras-i p.92
Convention: the closing string is the outermost on the right; the shading of the far left region is kept. -/
def closeRight : TangleB L s (a + 1) (b + 1) → TangleB L s a b :=
  Quot.map
    (fun w => ⟨Slice.cap a :: (w.1 ++ [Slice.cup b]),
      Nat.le_refl a, (w.2.add_right 1).append ⟨Nat.le_refl (b + 2), rfl⟩⟩)
    fun _ _ h => (h.append_right _).append_left [_]

/-- The tangle with its first string closed around the left and a new straight first string
added on the left of everything: the first end points on the top and bottom edges are joined by
a string that passes on the left of the tangle, and the new string passes on the left of that.

See more: jones-planar-algebras-i p.92
Convention: the new string keeps the shading of the far left region. -/
def capLeft : TangleB L s (a + 1) (b + 1) → TangleB L s (a + 1) (b + 1) :=
  Quot.map
    (fun w => ⟨Slice.cap 1 :: (w.1.map (Slice.shift 2) ++ [Slice.cup 1]),
      Nat.le_add_left 1 a, (valid_shift_two w.2).append ⟨Nat.le_add_left 3 b, rfl⟩⟩)
    fun _ _ h => ((h.map_shift 2).append_right _).append_left [_]

/-- The closure of a tangle: all its strings are closed around the right, the last one
innermost.

See more: jones-planar-algebras-i p.92
Convention: the strings are closed on the right, as in the right trace of the source. -/
def closure : (k : ℕ) → TangleB L s k k → TangleB L s 0 0
  | 0, T => T
  | k + 1, T => closure k T.closeRight

/-- On the tangle of a list of slices, `capLeft` gives the tangle of the list moved two strings
to the right, between a cap and a cup that have one string on their left. -/
theorem capLeft_ofWord (w : List (Slice L)) (hw : Valid s (a + 1) w (b + 1)) :
    (ofWord w hw).capLeft =
      ofWord (Slice.cap 1 :: (w.map (Slice.shift 2) ++ [Slice.cup 1]))
        ⟨Nat.le_add_left 1 a, (valid_shift_two hw).append ⟨Nat.le_add_left 3 b, rfl⟩⟩ :=
  rfl

end TangleB

end PlanarAlgebraB
