/-
Tests of the strict monoidal category of oriented planar tangles.
-/
import Canon.Topology.Knot.Tangle.OrientedPlanar

/-!
# Tests for the category of oriented planar tangles

All tests are about `OrientedPlanarTangleCat.monoidalCategory`; the rows of signs between which
a list of slices leads are written as objects, with the tensor product and the unit.

Lists of slices: the cups and caps of both directions between the rows that they join, and the
rows that they do not join (equal signs at the two ends, the sign read at the wrong end, too
few points, a wrong place); a zigzag, a circle, two nested circles and two circles side by
side; the slices that fit above a row, described by the row alone; the sum of the signs of a
row, which no list of slices changes.

Moves: the two zigzags, a zigzag inside a longer list, two exchanges of heights; a circle, a
cup and a cap with arrows that do not agree, a cap below a cup and two nested cups admit no
move.

Morphisms: every morphism is the class of a list of slices, and two lists give one morphism
exactly when a chain of moves joins them; the identity is the empty list and the composite
stacks the second tangle above the first; morphisms keep the sum of the signs, so that several
pairs of rows have no morphism; the four zigzag identities of cups and caps; the turning
number, which stacking and juxtaposition add up, separates the clockwise circle, the
anticlockwise circle and the empty tangle; two circles side by side and two nested circles with
the same turning number are different morphisms.

Tensor product: the tensor product of rows is concatenation, strictly associative and unital,
and the associator and the unitors are identities; the tensor product of two tangles puts the
second on the right of the first, at any height, and is strictly associative.
-/

namespace OrientedPlanarTangle

open CategoryTheory MonoidalCategory OrientedPlanarTangleCat

/-! ### Lists of slices between rows of signs -/

/-- A cup whose left end points up leads from the empty row to the row `(+, -)`. -/
theorem valid_cup_pos :
    Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, 1)] (of [1] ⊗ of [-1]).signs := by
  decide

/-- A cup whose left end points down leads from the empty row to the row `(-, +)`. -/
theorem valid_cup_neg :
    Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, -1)] (of [-1] ⊗ of [1]).signs := by
  decide

/-- The two ends of a cup have opposite signs: no cup leads from the empty row to the row
`(+, +)`, whatever the sign of its left end. -/
theorem not_valid_cup_equal_signs (s : ℤˣ) :
    ¬ Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, s)] (of [1] ⊗ of [1]).signs := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> decide

/-- The sign of a cup is the sign of its left end, not of its right end. -/
theorem not_valid_cup_right_sign :
    ¬ Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, 1)] (of [-1] ⊗ of [1]).signs := by
  decide

/-- A cap whose left end points up leads from the row `(+, -)` to the empty row. -/
theorem valid_cap_pos :
    Valid (of [1] ⊗ of [-1]).signs [(0, true, 1)] (𝟙_ OrientedPlanarTangleCat).signs := by
  decide

/-- A cap whose left end points down leads from the row `(-, +)` to the empty row. -/
theorem valid_cap_neg :
    Valid (of [-1] ⊗ of [1]).signs [(0, true, -1)] (𝟙_ OrientedPlanarTangleCat).signs := by
  decide

/-- The two ends of a cap have opposite signs: no cap closes the row `(+, +)`. -/
theorem not_valid_cap_equal_signs (s : ℤˣ) :
    ¬ Valid (of [1] ⊗ of [1]).signs [(0, true, s)] (𝟙_ OrientedPlanarTangleCat).signs := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> decide

/-- A cap must carry the sign of the left one of the two points that it joins. -/
theorem not_valid_cap_wrong_sign :
    ¬ Valid (of [-1] ⊗ of [1]).signs [(0, true, 1)] (𝟙_ OrientedPlanarTangleCat).signs := by
  decide

/-- A cap joins two points: it does not fit above a single point. -/
theorem not_valid_cap_one_point (s : ℤˣ) :
    ¬ Valid (of [1] ⊗ 𝟙_ OrientedPlanarTangleCat).signs [(0, true, s)]
      (𝟙_ OrientedPlanarTangleCat).signs := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> decide

/-- A cap removes the two points that it joins, and no other. -/
theorem not_valid_cap_keeps :
    ¬ Valid (of [1] ⊗ of [-1]).signs [(0, true, 1)] (of [1] ⊗ of [-1]).signs := by
  decide

/-- A cup cannot have more strands on its left than the row has points. -/
theorem not_valid_cup_beyond :
    ¬ Valid (𝟙_ OrientedPlanarTangleCat).signs [(1, false, 1)] (of [1] ⊗ of [-1]).signs := by
  decide

/-- A cup between two upward strands. -/
theorem valid_cup_between :
    Valid (of [1] ⊗ of [1]).signs [(1, false, -1)] (of [1] ⊗ of [-1, 1] ⊗ of [1]).signs := by
  decide

/-- A cup is inserted after the strands on its left, not elsewhere. -/
theorem not_valid_cup_misplaced :
    ¬ Valid (of [1] ⊗ of [1]).signs [(1, false, -1)] (of [-1, 1] ⊗ of [1] ⊗ of [1]).signs := by
  decide

/-- A cap that joins the second and third of four points. -/
theorem valid_cap_between :
    Valid (of [1] ⊗ of [-1, 1] ⊗ of [1]).signs [(1, true, -1)] (of [1] ⊗ of [1]).signs := by
  decide

/-- A cap joins the two points after the strands on its left, not two others. -/
theorem not_valid_cap_misplaced :
    ¬ Valid (of [1] ⊗ of [-1, 1] ⊗ of [1]).signs [(0, true, -1)] (of [1] ⊗ of [1]).signs := by
  decide

/-- The empty list of slices, the vertical strands, leads from a row to itself only. -/
theorem valid_nil_iff (ε ε' : List ℤˣ) : Valid ε [] ε' ↔ ε = ε' :=
  Iff.rfl

/-- A zigzag on an upward strand: a cup on its right, then a cap on its left. -/
theorem valid_snake :
    Valid (of [1] ⊗ 𝟙_ OrientedPlanarTangleCat).signs [(1, false, -1), (0, true, 1)]
      (𝟙_ OrientedPlanarTangleCat ⊗ of [1]).signs := by
  decide

/-- A circle: a cup and a cap above it. -/
theorem valid_circle :
    Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, 1), (0, true, 1)]
      (𝟙_ OrientedPlanarTangleCat).signs := by
  decide

/-- A cup cannot be closed by the cap of the other direction. -/
theorem not_valid_circle_mixed :
    ¬ Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, 1), (0, true, -1)]
      (𝟙_ OrientedPlanarTangleCat).signs := by
  decide

/-- Slices are read from bottom to top: the cap of a circle does not come first. -/
theorem not_valid_circle_reversed :
    ¬ Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, true, 1), (0, false, 1)]
      (𝟙_ OrientedPlanarTangleCat).signs := by
  decide

/-- Two nested circles, and two circles side by side. -/
theorem valid_two_circles :
    Valid (𝟙_ OrientedPlanarTangleCat).signs
        [(0, false, 1), (1, false, -1), (1, true, -1), (0, true, 1)]
        (𝟙_ OrientedPlanarTangleCat).signs ∧
      Valid (𝟙_ OrientedPlanarTangleCat).signs
        [(0, false, 1), (2, false, -1), (2, true, -1), (0, true, 1)]
        (𝟙_ OrientedPlanarTangleCat).signs := by
  decide

/-- A slice fits above a row exactly when the row is made of as many signs as the slice has
strands on its left, then of the signs of its lower ends, then of further signs; the row above
it has the signs of its upper ends in their place. -/
theorem Slice.fits_iff_exists (g : Slice) (ε : List ℤˣ) :
    g.Fits ε ↔ ∃ l r : List ℤˣ, l.length = g.pos ∧ ε = l ++ g.bot ++ r ∧
      g.out ε = l ++ g.top ++ r := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨ε.take g.pos, ε.drop (g.pos + g.bot.length), ?_, ?_, rfl⟩
    · rw [List.length_take]; omega
    · conv_lhs => rw [← List.take_append_drop g.pos ε,
        ← List.take_append_drop g.bot.length (ε.drop g.pos), h2, List.drop_drop]
      rw [List.append_assoc]
  · rintro ⟨l, r, hl, rfl, -⟩
    refine ⟨by simp only [List.length_append]; omega, ?_⟩
    rw [List.append_assoc, List.drop_left' hl, List.take_left']
    rfl

/-- The signs of the two ends of a cup or cap cancel, on either side of the slice. -/
theorem Slice.sum_bot_top (g : Slice) :
    (g.bot.map Units.val).sum = 0 ∧ (g.top.map Units.val).sum = 0 := by
  rcases g with ⟨i, _ | _, s⟩ <;> simp [Slice.bot, Slice.top]

/-- Along a list of slices the signs of a row keep their sum: as many points pointing up,
counted with sign, enter a tangle from below as leave it above. -/
theorem Valid.sum_signs {ε ε' : List ℤˣ} {w : List Slice} (h : Valid ε w ε') :
    (ε.map Units.val).sum = (ε'.map Units.val).sum := by
  induction w generalizing ε with
  | nil => cases h; rfl
  | cons g w ih =>
    rw [← ih h.2]
    obtain ⟨l, r, -, e, e'⟩ := (Slice.fits_iff_exists g ε).1 h.1
    rw [e', e]
    simp only [List.map_append, List.sum_append, (Slice.sum_bot_top g).1,
      (Slice.sum_bot_top g).2]

/-- No list of slices leads from the empty row to a single point, to the row `(+, +)`, or from
an upward point to a downward point. -/
theorem not_valid_of_sum_signs (w : List Slice) :
    ¬ Valid (𝟙_ OrientedPlanarTangleCat).signs w (of [1] ⊗ 𝟙_ OrientedPlanarTangleCat).signs ∧
      ¬ Valid (𝟙_ OrientedPlanarTangleCat).signs w (of [1] ⊗ of [1]).signs ∧
      ¬ Valid (of [1] ⊗ 𝟙_ OrientedPlanarTangleCat).signs w (of [-1]).signs := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd h.sum_signs (by decide)

/-! ### Moves

Each move is stated with the rows between which its two lists of slices lead. -/

/-- Removing a zigzag whose cap lies on the left of its cup is a move between tangles from the
point `+` to itself. -/
theorem step_snake_left :
    Valid (of [1] ⊗ 𝟙_ OrientedPlanarTangleCat).signs [(1, false, -1), (0, true, 1)]
        (𝟙_ OrientedPlanarTangleCat ⊗ of [1]).signs ∧
      Valid (of [1] ⊗ 𝟙_ OrientedPlanarTangleCat).signs []
        (𝟙_ OrientedPlanarTangleCat ⊗ of [1]).signs ∧
      Step [(1, false, -1), (0, true, 1)] [] :=
  ⟨by decide, by decide, [], [], [(1, false, -1), (0, true, 1)], [], rfl, rfl,
    Or.inl ⟨⟨0, -1, Or.inl (by decide)⟩, rfl⟩⟩

/-- Removing a zigzag whose cap lies on the right of its cup is a move between tangles from the
point `+` to itself. -/
theorem step_snake_right :
    Valid (𝟙_ OrientedPlanarTangleCat ⊗ of [1]).signs [(0, false, 1), (1, true, -1)]
        (of [1] ⊗ 𝟙_ OrientedPlanarTangleCat).signs ∧
      Valid (𝟙_ OrientedPlanarTangleCat ⊗ of [1]).signs []
        (of [1] ⊗ 𝟙_ OrientedPlanarTangleCat).signs ∧
      Step [(0, false, 1), (1, true, -1)] [] :=
  ⟨by decide, by decide, [], [], [(0, false, 1), (1, true, -1)], [], rfl, rfl,
    Or.inl ⟨⟨0, 1, Or.inr (by decide)⟩, rfl⟩⟩

/-- A zigzag is removed inside a longer list: a circle with a zigzag on its left side becomes
the circle. -/
theorem step_snake_inside :
    Valid (𝟙_ OrientedPlanarTangleCat).signs
        [(0, false, 1), (0, false, 1), (1, true, -1), (0, true, 1)]
        (𝟙_ OrientedPlanarTangleCat).signs ∧
      Step [(0, false, 1), (0, false, 1), (1, true, -1), (0, true, 1)]
        [(0, false, 1), (0, true, 1)] :=
  ⟨by decide, [(0, false, 1)], [(0, true, 1)], [(0, false, 1), (1, true, -1)], [], rfl, rfl,
    Or.inl ⟨⟨0, 1, Or.inr (by decide)⟩, rfl⟩⟩

/-- Two cups side by side exchange heights: the upper one, which has the two ends of the lower
one on its left, then has no strand on its left. -/
theorem step_exchange_cups :
    Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, 1), (2, false, -1)]
        (of [1, -1] ⊗ of [-1, 1]).signs ∧
      Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, -1), (0, false, 1)]
        (of [1, -1] ⊗ of [-1, 1]).signs ∧
      Step [(0, false, 1), (2, false, -1)] [(0, false, -1), (0, false, 1)] :=
  ⟨by decide, by decide, [], [], [(0, false, 1), (2, false, -1)],
    [(0, false, -1), (0, false, 1)], rfl, rfl, Or.inr ⟨(0, false, 1), false, -1, 0, rfl, rfl⟩⟩

/-- A cup one strand to the right of a cap moves below it, where the two ends of the cap are
two more strands on its left. -/
theorem step_exchange_cap_cup :
    Valid (of [1, -1] ⊗ of [1]).signs [(0, true, 1), (1, false, 1)]
        (of [1] ⊗ of [1, -1]).signs ∧
      Valid (of [1, -1] ⊗ of [1]).signs [(3, false, 1), (0, true, 1)]
        (of [1] ⊗ of [1, -1]).signs ∧
      Step [(0, true, 1), (1, false, 1)] [(3, false, 1), (0, true, 1)] :=
  ⟨by decide, by decide, [], [], [(0, true, 1), (1, false, 1)],
    [(3, false, 1), (0, true, 1)], rfl, rfl, Or.inr ⟨(0, true, 1), false, 1, 1, rfl, rfl⟩⟩

/-- A move on a list of two slices removes a zigzag or exchanges the heights of the two. -/
theorem step_pair_iff (a b : Slice) (w' : List Slice) :
    Step [a, b] w' ↔ (Snake [a, b] ∧ w' = []) ∨ Exchange [a, b] w' := by
  constructor
  · rintro ⟨u, v, l, l', h1, rfl, h⟩
    have hl : l.length = 2 := by
      rcases h with ⟨⟨i, s, rfl | rfl⟩, -⟩ | ⟨g, c, s, d, rfl, -⟩ <;> rfl
    have hlen := congrArg List.length h1
    simp only [List.length_append, List.length_cons, List.length_nil, hl] at hlen
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [List.nil_append, List.append_nil] at h1
    subst h1
    simpa using h
  · intro h
    exact ⟨[], [], [a, b], w', rfl, by simp, h⟩

/-- A circle is a tangle from the empty row to itself that no move removes. -/
theorem not_step_circle :
    Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, 1), (0, true, 1)]
        (𝟙_ OrientedPlanarTangleCat).signs ∧
      ¬ Step [(0, false, 1), (0, true, 1)] [] := by
  refine ⟨by decide, ?_⟩
  rw [step_pair_iff]
  rintro (⟨⟨i, s, h | h⟩, -⟩ | ⟨g, c, s, d, -, h⟩) <;> simp at h

/-- A cup and a cap that share a leg but whose arrows do not agree are no zigzag. -/
theorem not_step_snake_signs : ¬ Step [(0, false, 1), (1, true, 1)] [] := by
  rw [step_pair_iff]
  rintro (⟨⟨i, s, h | h⟩, -⟩ | ⟨g, c, s, d, -, h⟩) <;> simp at h
  exact absurd (h.1.2.trans (neg_eq_iff_eq_neg.2 h.2.2).symm) (by decide)

/-- A cap below a cup, which leads from the row `(+, -, +)` to itself, is no zigzag: in a
zigzag the cup comes first. -/
theorem not_step_cap_cup :
    Valid (of [1] ⊗ of [-1, 1]).signs [(1, true, -1), (0, false, 1)]
        (of [1, -1] ⊗ of [1]).signs ∧
      ¬ Step [(1, true, -1), (0, false, 1)] [] := by
  refine ⟨by decide, ?_⟩
  rw [step_pair_iff]
  rintro (⟨⟨i, s, h | h⟩, -⟩ | ⟨g, c, s, d, -, h⟩) <;> simp at h

/-- A cup between the two legs of a cup below it cannot be moved below that cup: the two do
not exchange heights, in either direction. -/
theorem not_step_nested_cups :
    Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, 1), (1, false, 1)]
        (of [1] ⊗ of [1, -1] ⊗ of [-1]).signs ∧
      ¬ Step [(0, false, 1), (1, false, 1)] [(1, false, 1), (0, false, 1)] ∧
      ¬ Step [(1, false, 1), (0, false, 1)] [(0, false, 1), (1, false, 1)] := by
  refine ⟨by decide, ?_, ?_⟩ <;> rw [step_pair_iff] <;>
    rintro (⟨-, h⟩ | ⟨g, c, s, d, h, -⟩) <;> simp at h
  all_goals obtain ⟨rfl, h, -⟩ := h
  all_goals simp [Slice.pos, Slice.top] at h
  all_goals omega

/-- In a height exchange the cup that moves below the other keeps its distance to it: two cups
side by side do not become a cup with one strand on its left below the other. -/
theorem not_step_exchange_shifted :
    Valid (𝟙_ OrientedPlanarTangleCat).signs [(0, false, 1), (2, false, -1)]
        (of [1, -1] ⊗ of [-1, 1]).signs ∧
      ¬ Step [(0, false, 1), (2, false, -1)] [(1, false, -1), (0, false, 1)] := by
  refine ⟨by decide, ?_⟩
  rw [step_pair_iff]
  rintro (⟨-, h⟩ | ⟨g, c, s, d, h, h'⟩) <;> simp at h
  obtain ⟨rfl, h, -⟩ := h
  simp [Slice.pos, Slice.top, Slice.bot] at h h'
  omega

/-- The sum of the signs of the left ends of the cups and caps of a list of slices. -/
def signSum (w : List Slice) : ℤ :=
  (w.map fun g => (g.2.2 : ℤ)).sum

/-- A move does not change the sum of the signs of the left ends: the cup and the cap of a
zigzag have opposite signs. -/
theorem signSum_eq_of_step {w w' : List Slice} (h : Step w w') : signSum w = signSum w' := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  rcases h with ⟨⟨i, s, rfl | rfl⟩, rfl⟩ | ⟨g, c, s, d, rfl, rfl⟩ <;>
    simp [signSum, add_left_comm]

/-! ### Tangles up to isotopy -/

/-- Every oriented planar tangle is the class of a list of slices that leads from its lower
row of signs to its upper row. -/
theorem exists_ofWord {ε ε' : List ℤˣ} (f : OrientedPlanarTangle ε ε') :
    ∃ (w : List Slice) (h : Valid ε w ε'), f = ofWord w h := by
  obtain ⟨a⟩ := f
  exact ⟨a.1, a.2, rfl⟩

/-- Two lists of slices between the same rows give the same tangle exactly when a chain of
moves, forwards or backwards, through lists between these rows joins them. -/
theorem ofWord_eq_iff {ε ε' : List ℤˣ} {w w' : List Slice} (h : Valid ε w ε')
    (h' : Valid ε w' ε') :
    ofWord w h = ofWord w' h' ↔
      Relation.EqvGen (fun a b : { w : List Slice // Valid ε w ε' } => Step a.1 b.1)
        ⟨w, h⟩ ⟨w', h'⟩ :=
  Quot.eq

/-- The zigzag with its cap on the right of its cup is isotopic to a vertical strand, whatever
the direction of the strand. -/
theorem ofWord_snake_right (s : ℤˣ) (h : Valid [s] [(0, false, s), (1, true, -s)] [s]) :
    ofWord [(0, false, s), (1, true, -s)] h = id [s] :=
  Quot.sound ⟨[], [], [(0, false, s), (1, true, -s)], [], rfl, rfl,
    Or.inl ⟨⟨0, s, Or.inr rfl⟩, rfl⟩⟩

/-- The zigzag with its cap on the left of its cup is isotopic to a vertical strand, whatever
the direction of the strand. -/
theorem ofWord_snake_left (s : ℤˣ) (h : Valid [-s] [(1, false, s), (0, true, -s)] [-s]) :
    ofWord [(1, false, s), (0, true, -s)] h = id [-s] :=
  Quot.sound ⟨[], [], [(1, false, s), (0, true, -s)], [], rfl, rfl,
    Or.inl ⟨⟨0, s, Or.inl rfl⟩, rfl⟩⟩

/-- The two zigzags are lists of slices from a point to itself, for both signs. -/
theorem valid_snakes (s : ℤˣ) :
    Valid [s] [(0, false, s), (1, true, -s)] [s] ∧
      Valid [-s] [(1, false, s), (0, true, -s)] [-s] := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> decide

/-- The turning number of an oriented planar tangle, counted in half turns: a cup or a cap
counts `1` when the tangle runs through it anticlockwise and `-1` when it runs through it
clockwise.  A cup is run through anticlockwise, and a cap clockwise, when its left end points
down and up respectively, so that the count is minus the sum of the signs of the left ends. -/
def turning {ε ε' : List ℤˣ} (f : OrientedPlanarTangle ε ε') : ℤ :=
  Quot.lift (fun w : { w : List Slice // Valid ε w ε' } => -signSum w.1)
    (fun _ _ h => congrArg Neg.neg (signSum_eq_of_step h)) f

/-- The turning number of the class of a list of slices. -/
theorem turning_ofWord {ε ε' : List ℤˣ} {w : List Slice} (h : Valid ε w ε') :
    turning (ofWord w h) = -signSum w :=
  rfl

/-- The clockwise and the anticlockwise circle are different endomorphisms of the empty row,
and neither is its identity: their turning numbers are `-2`, `2` and `0`. -/
theorem circle_ne :
    (ofWord [(0, false, 1), (0, true, 1)] (by decide) :
        𝟙_ OrientedPlanarTangleCat ⟶ 𝟙_ OrientedPlanarTangleCat) ≠
        ofWord [(0, false, -1), (0, true, -1)] (by decide) ∧
      (ofWord [(0, false, 1), (0, true, 1)] (by decide) :
        𝟙_ OrientedPlanarTangleCat ⟶ 𝟙_ OrientedPlanarTangleCat) ≠
        𝟙 (𝟙_ OrientedPlanarTangleCat) ∧
      (ofWord [(0, false, -1), (0, true, -1)] (by decide) :
        𝟙_ OrientedPlanarTangleCat ⟶ 𝟙_ OrientedPlanarTangleCat) ≠
        𝟙 (𝟙_ OrientedPlanarTangleCat) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    exact absurd (congrArg turning h) (by decide)

/-- The number of the cups and caps of a list of slices that have an even number of strands on
their left, minus the number of those that have an odd number of strands on their left. -/
def paritySum (w : List Slice) : ℤ :=
  (w.map fun g => (-1 : ℤ) ^ g.pos).sum

/-- A move does not change this count: the cup and the cap of a zigzag are neighbours, and a
height exchange moves a cup or a cap sideways by two strands. -/
theorem paritySum_eq_of_step {w w' : List Slice} (h : Step w w') :
    paritySum w = paritySum w' := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  rcases h with ⟨⟨i, s, rfl | rfl⟩, rfl⟩ | ⟨⟨p, b, t⟩, c, s, d, rfl, rfl⟩
  · simp [paritySum, Slice.pos, pow_succ]
  · simp [paritySum, Slice.pos, pow_succ]
  · cases b <;> simp [paritySum, Slice.pos, Slice.top, Slice.bot, pow_add] <;>
      exact add_left_comm _ _ _

/-- Two clockwise circles side by side and two nested clockwise circles are different
endomorphisms of the empty row, although their turning numbers agree: in the first tangle all
four cups and caps have no strand on their left, in the second one the inner cup and the inner
cap have one. -/
theorem nested_circles_ne :
    (ofWord [(0, false, 1), (0, true, 1), (0, false, 1), (0, true, 1)] (by decide) :
        𝟙_ OrientedPlanarTangleCat ⟶ 𝟙_ OrientedPlanarTangleCat) ≠
        ofWord [(0, false, 1), (1, false, 1), (1, true, 1), (0, true, 1)] (by decide) ∧
      turning (ofWord [(0, false, 1), (0, true, 1), (0, false, 1), (0, true, 1)] (by decide) :
        OrientedPlanarTangle [] []) =
        turning (ofWord [(0, false, 1), (1, false, 1), (1, true, 1), (0, true, 1)] (by decide) :
          OrientedPlanarTangle [] []) := by
  refine ⟨fun h => ?_, by decide⟩
  have h' := congrArg (Quot.lift (fun w : { w : List Slice // Valid [] w [] } => paritySum w.1)
    (fun _ _ h => paritySum_eq_of_step h)) h
  exact absurd h' (by decide)

end OrientedPlanarTangle

namespace OrientedPlanarTangleCat

open CategoryTheory MonoidalCategory OrientedPlanarTangle

/-! ### Objects and the tensor product of rows -/

/-- The tensor product of two rows of signs is their concatenation, the second row on the
right, and the unit is the empty row. -/
theorem tensorObj_of (ε ε' : List ℤˣ) :
    of ε ⊗ of ε' = of (ε ++ ε') ∧ 𝟙_ OrientedPlanarTangleCat = of [] :=
  ⟨rfl, rfl⟩

/-- The rows `(+, -)` and `(-, +)` are different objects, and their tensor product is the row
`(+, -, -, +)`, not the row `(-, +, +, -)`. -/
theorem tensorObj_pos_neg :
    of [1, -1] ≠ of [-1, 1] ∧ of [1, -1] ⊗ of [-1, 1] = of [1, -1, -1, 1] ∧
      of [1, -1] ⊗ of [-1, 1] ≠ of [-1, 1, 1, -1] := by
  refine ⟨?_, rfl, ?_⟩ <;> exact fun h => absurd (congrArg signs h) (by decide)

/-- The tensor product is strict on objects: it is associative, and the empty row is a unit on
both sides. -/
theorem tensorObj_strict (X Y Z : OrientedPlanarTangleCat) :
    (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) ∧ 𝟙_ OrientedPlanarTangleCat ⊗ X = X ∧
      X ⊗ 𝟙_ OrientedPlanarTangleCat = X :=
  ⟨of_append_assoc X Y Z, of_nil_append X, of_append_nil X⟩

/-- The associator and the two unitors are the identities that the equalities of rows give. -/
theorem associator_unitors_eq (X Y Z : OrientedPlanarTangleCat) :
    (α_ X Y Z).hom = eqToHom (tensorObj_strict X Y Z).1 ∧
      (λ_ X).hom = eqToHom (tensorObj_strict X Y Z).2.1 ∧
      (ρ_ X).hom = eqToHom (tensorObj_strict X Y Z).2.2 :=
  ⟨rfl, rfl, rfl⟩

/-! ### Morphisms, composition and identities -/

/-- Every morphism is the class of a list of slices from the signs of its source to the signs
of its target, and the identity is the class of the empty list.  The composite of two classes
is the class of the list of the first followed by the list of the second: the second tangle is
stacked above the first.  The tensor product of two classes is the class of the first list
followed by the second list moved to the right of the upper row of the first: the second
tangle is put on the right of the first. -/
theorem hom_eq_ofWord {X Y Z X' Y' : OrientedPlanarTangleCat} (f : X ⟶ Y)
    {w w' v : List Slice} (h : Valid X.signs w Y.signs) (h' : Valid Y.signs w' Z.signs)
    (hv : Valid X'.signs v Y'.signs) :
    (∃ (u : List Slice) (hu : Valid X.signs u Y.signs), f = ofWord u hu) ∧
      𝟙 X = ofWord [] rfl ∧
      ((ofWord w h : X ⟶ Y) ≫ (ofWord w' h' : Y ⟶ Z) : X ⟶ Z) =
        ofWord (w ++ w') (h.append h') ∧
      ((ofWord w h : X ⟶ Y) ⊗ₘ (ofWord v hv : X' ⟶ Y') : X ⊗ X' ⟶ Y ⊗ Y') =
        ofWord (w ++ v.map (Slice.shift Y.signs.length))
          ((h.append_right X'.signs).append (hv.shift Y.signs)) :=
  ⟨exists_ofWord f, rfl, rfl, rfl⟩

/-- The signs of the source and of the target of a morphism have the same sum. -/
theorem sum_signs_eq_of_hom {X Y : OrientedPlanarTangleCat} (f : X ⟶ Y) :
    (X.signs.map Units.val).sum = (Y.signs.map Units.val).sum := by
  obtain ⟨a⟩ := f
  exact a.2.sum_signs

/-- There is no morphism from the empty row to a single point or to the row `(+, +)`, and none
from an upward point to a downward point. -/
theorem isEmpty_hom :
    IsEmpty (𝟙_ OrientedPlanarTangleCat ⟶ of [1]) ∧
      IsEmpty (𝟙_ OrientedPlanarTangleCat ⟶ of [1, 1]) ∧ IsEmpty (of [1] ⟶ of [-1]) := by
  refine ⟨⟨fun f => ?_⟩, ⟨fun f => ?_⟩, ⟨fun f => ?_⟩⟩ <;>
    exact absurd (sum_signs_eq_of_hom f) (by decide)

/-- The cup whose left end has the sign `s`, a morphism from the empty row. -/
def cup (s : ℤˣ) : 𝟙_ OrientedPlanarTangleCat ⟶ of [s, -s] :=
  ofWord [(0, false, s)] ⟨⟨le_refl _, rfl⟩, rfl⟩

/-- The cap whose left end has the sign `s`, a morphism to the empty row. -/
def cap (s : ℤˣ) : of [s, -s] ⟶ 𝟙_ OrientedPlanarTangleCat :=
  ofWord [(0, true, s)] ⟨⟨le_refl _, rfl⟩, rfl⟩

/-- The zigzag identity for an upward strand, the cap on the right of the cup. -/
theorem cup_cap_zigzag_pos_right :
    (cup 1 ▷ of [1] : of [1] ⟶ of [1, -1, 1]) ≫
      (of [1] ◁ cap (-1) : of [1, -1, 1] ⟶ of [1]) = 𝟙 (of [1]) :=
  ofWord_snake_right 1 (by decide)

/-- The zigzag identity for a downward strand, the cap on the left of the cup. -/
theorem cup_cap_zigzag_neg_left :
    (of [-1] ◁ cup 1 : of [-1] ⟶ of [-1, 1, -1]) ≫
      (cap (-1) ▷ of [-1] : of [-1, 1, -1] ⟶ of [-1]) = 𝟙 (of [-1]) :=
  ofWord_snake_left 1 (by decide)

/-- The zigzag identity for a downward strand, the cap on the right of the cup. -/
theorem cup_cap_zigzag_neg_right :
    (cup (-1) ▷ of [-1] : of [-1] ⟶ of [-1, 1, -1]) ≫
      (of [-1] ◁ cap 1 : of [-1, 1, -1] ⟶ of [-1]) = 𝟙 (of [-1]) :=
  Quot.sound ⟨[], [], [(0, false, -1), (1, true, 1)], [], rfl, rfl,
    Or.inl ⟨⟨0, -1, Or.inr (by decide)⟩, rfl⟩⟩

/-- The zigzag identity for an upward strand, the cap on the left of the cup. -/
theorem cup_cap_zigzag_pos_left :
    (of [1] ◁ cup (-1) : of [1] ⟶ of [1, -1, 1]) ≫
      (cap 1 ▷ of [1] : of [1, -1, 1] ⟶ of [1]) = 𝟙 (of [1]) :=
  Quot.sound ⟨[], [], [(1, false, -1), (0, true, 1)], [], rfl, rfl,
    Or.inl ⟨⟨0, -1, Or.inl (by decide)⟩, rfl⟩⟩

/-- A cup closed by the cap of the same direction is a circle, clockwise when the left ends
point up; the two circles are different endomorphisms of the empty row, neither is its
identity, and a cap followed by a cup is not a pair of vertical strands. -/
theorem cup_comp_cap_ne :
    cup 1 ≫ cap 1 ≠ cup (-1) ≫ cap (-1) ∧ cup 1 ≫ cap 1 ≠ 𝟙 (𝟙_ OrientedPlanarTangleCat) ∧
      cup (-1) ≫ cap (-1) ≠ 𝟙 (𝟙_ OrientedPlanarTangleCat) ∧ cap 1 ≫ cup 1 ≠ 𝟙 (of [1, -1]) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    exact absurd (congrArg turning h) (by decide)

/-- The clockwise circle makes two clockwise half turns and the anticlockwise circle two
anticlockwise ones. -/
theorem turning_cup_comp_cap :
    turning (cup 1 ≫ cap 1) = -2 ∧ turning (cup (-1) ≫ cap (-1)) = 2 := by
  decide

/-- Vertical strands do not turn, and the turning numbers of two tangles add up when they are
stacked and when they are put side by side. -/
theorem turning_id_comp_tensorHom {X Y Z X' Y' : OrientedPlanarTangleCat} (f : X ⟶ Y)
    (g : Y ⟶ Z) (k : X' ⟶ Y') :
    turning (𝟙 X) = 0 ∧ turning (f ≫ g) = turning f + turning g ∧
      turning (f ⊗ₘ k) = turning f + turning k := by
  obtain ⟨a⟩ := f
  obtain ⟨b⟩ := g
  obtain ⟨c⟩ := k
  refine ⟨rfl, ?_, ?_⟩
  · show -signSum (a.1 ++ b.1) = -signSum a.1 + -signSum b.1
    simp only [signSum, List.map_append, List.sum_append]
    exact neg_add _ _
  · show -signSum (a.1 ++ c.1.map (Slice.shift Y.signs.length)) = -signSum a.1 + -signSum c.1
    simp only [signSum, List.map_append, List.sum_append, List.map_map]
    have e : ((fun g : Slice => (g.2.2 : ℤ)) ∘ Slice.shift Y.signs.length) =
        fun g : Slice => (g.2.2 : ℤ) := rfl
    rw [e]
    exact neg_add _ _

/-! ### The tensor product of tangles -/

/-- The heights in a tensor product do not matter: the second tangle beside vertical strands
may be put below or above the first tangle beside vertical strands. -/
theorem tensorHom_eq_whisker_comp {X₁ Y₁ X₂ Y₂ : OrientedPlanarTangleCat} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) : f ⊗ₘ g = (X₁ ◁ g) ≫ (f ▷ Y₂) ∧ f ⊗ₘ g = (f ▷ X₂) ≫ (Y₁ ◁ g) :=
  ⟨tensorHom_def' f g, tensorHom_def f g⟩

/-- Two cups side by side: the second cup has the two ends of the first on its left when it
lies above the first, and no strand on its left when it lies below. -/
theorem cup_tensorHom_cup :
    (cup 1 ⊗ₘ cup (-1) : 𝟙_ OrientedPlanarTangleCat ⟶ of [1, -1, -1, 1]) =
        ofWord [(0, false, 1), (2, false, -1)] (by decide) ∧
      (cup 1 ⊗ₘ cup (-1) : 𝟙_ OrientedPlanarTangleCat ⟶ of [1, -1, -1, 1]) =
        ofWord [(0, false, -1), (0, false, 1)] (by decide) :=
  ⟨rfl, Quot.sound step_exchange_cups.2.2⟩

/-- The tensor product of morphisms is strictly associative: three cups side by side are one
morphism, however they are bracketed. -/
theorem cup_tensorHom_assoc :
    ((cup 1 ⊗ₘ cup 1) ⊗ₘ cup 1 : 𝟙_ OrientedPlanarTangleCat ⟶ of [1, -1, 1, -1, 1, -1]) =
      cup 1 ⊗ₘ (cup 1 ⊗ₘ cup 1) :=
  rfl

/-- The tensor product of morphisms is associative up to the equalities of rows at the two
ends. -/
theorem tensorHom_assoc {X₁ X₂ X₃ Y₁ Y₂ Y₃ : OrientedPlanarTangleCat} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    (f₁ ⊗ₘ f₂) ⊗ₘ f₃ = eqToHom (tensorObj_strict X₁ X₂ X₃).1 ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫
      eqToHom (tensorObj_strict Y₁ Y₂ Y₃).1.symm :=
  associator_conjugation f₁ f₂ f₃

end OrientedPlanarTangleCat
