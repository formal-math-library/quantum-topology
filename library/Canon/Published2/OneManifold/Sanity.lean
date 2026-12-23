/-
Tests for the one-manifold underlying a sliced tangle diagram.
-/
import Canon.BorderedKnot.Minimum
import Canon.Diagram.Sliced.Sanity
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows
import Canon.Published2.OneManifold

/-!
# Tests for the one-manifold underlying a tangle diagram

* The strands match the end points in pairs: every end point is matched with exactly one end point,
  which is another one, and matching is symmetric.
* Values: in a diagram with a single crossing, maximum or minimum beside vertical strands this is
  the one-manifold of a crossing, a maximum or a minimum. A diagram without rows has vertical
  strands.
* Matchings of two diagrams, one on top of the other, are put together.
-/

namespace Published2.OneManifold.Sanity

open Diagram Diagram.Sliced Relation

variable {w v : List (List Elementary)} {b t : ℕ} {p q q' : ℕ ⊕ ℕ}

/-- `p` is an end point of a diagram with `b` points at the bottom and `t` points at the top. -/
def IsEndPoint (b t : ℕ) : ℕ ⊕ ℕ → Prop :=
  Sum.elim (· < b) (· < t)

/-- The strand that starts at an end point. -/
def start (w : List (List Elementary)) (p : ℕ ⊕ ℕ) : ℕ × Bool × ℕ :=
  p.elim (fun t => (w.length, true, t)) fun t => (0, false, t)

theorem isMatched_iff : IsMatched w p q ↔ ReflTransGen (Passes w) (start w p) (turn (start w q)) := by
  cases q <;> rfl

theorem start_injective (w : List (List Elementary)) : Function.Injective (start w) := by
  rintro (a | a) (b | b) h <;> simp_all [start]

/-- A strand that starts at an end point comes from no row, and one that ends there goes on to
none. -/
theorem not_passes_start (z : ℕ × Bool × ℕ) :
    ¬ Passes w z (start w p) ∧ ¬ Passes w (turn (start w p)) z := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨i, s, e, hs, -, h⟩
    have := (List.getElem?_eq_some_iff.1 hs).1
    cases p
    all_goals
      simp only [start, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      rw [← h.2] at h
      simp at h
    omega
  · have := (exists_passes_iff (w := w) (x := turn (start w p)) (by cases p <;> simp [turn, start])).1
      ⟨z, h⟩
    cases p <;> simp [turn, start] at this

/-- An end point is matched with one end point only. -/
theorem isMatched_unique (h : IsMatched w p q) (h' : IsMatched w p q') : q = q' := by
  have key : ∀ {q q'}, ReflTransGen (Passes w) (turn (start w q)) (turn (start w q')) → q = q' :=
    fun {q q'} h => by
      rcases h.cases_head with h | ⟨y, hy, -⟩
      · exact start_injective w (by simpa [turn_turn] using congrArg turn h)
      · exact ((not_passes_start y).2 hy).elim
  rcases ReflTransGen.total_of_right_unique (r := Passes w) (fun _ _ _ => passes_unique)
    (isMatched_iff.1 h) (isMatched_iff.1 h') with h | h
  exacts [key h, (key h).symm]

theorem start_lt (hw : IsSliced w b t) (hp : IsEndPoint b t p) :
    (start w p).2.2 < lineLength w t (start w p).1 := by
  cases p
  · exact hp.trans_eq (lineLength_length hw).symm
  · exact hp

/-- Matching is symmetric, and end points are matched with end points. -/
theorem isMatched_symm (hw : IsSliced w b t) (hp : IsEndPoint b t p) (h : IsMatched w p q) :
    IsEndPoint b t q ∧ IsMatched w q p := by
  obtain ⟨h1, h2⟩ := reflTransGen_turn hw (start_lt hw hp) (isMatched_iff.1 h)
  rw [turn_turn] at h2
  refine ⟨?_, isMatched_iff.2 h2⟩
  cases q
  · exact h1.trans_eq (lineLength_length hw)
  · exact h1

/-- **The strands match the end points in pairs.**  Every end point of a sliced tangle diagram is
matched with exactly one end point. -/
theorem existsUnique_isMatched (hw : IsSliced w b t) (hp : IsEndPoint b t p) :
    ∃! q, IsMatched w p q := by
  obtain ⟨⟨j, c, a⟩, h, hy⟩ := exists_reflTransGen_passes hw
    (by cases p <;> simp [start]) (start_lt hw hp) fun z => (not_passes_start z).1
  refine existsUnique_of_exists_of_unique ?_ fun _ _ => isMatched_unique
  cases c
  · obtain rfl : j = w.length := by simpa using hy
    exact ⟨.inl a, h⟩
  · obtain rfl : j = 0 := by simpa using hy
    exact ⟨.inr a, h⟩

/-- `y` is reached from `x` through `n` rows. -/
def Steps (w : List (List Elementary)) : ℕ → ℕ × Bool × ℕ → ℕ × Bool × ℕ → Prop
  | 0, x, y => x = y
  | n + 1, x, y => ∃ z, Passes w x z ∧ Steps w n z y

theorem Steps.exists_last {y : ℕ × Bool × ℕ} : ∀ {n : ℕ} {x}, Steps w (n + 1) x y →
    ∃ z, Steps w n x z ∧ Passes w z y
  | 0, x, ⟨_, h, rfl⟩ => ⟨x, rfl, h⟩
  | _ + 1, _, ⟨z, h, h'⟩ => (Steps.exists_last h').imp fun _ h'' => ⟨⟨z, h, h''.1⟩, h''.2⟩

theorem exists_steps {x y : ℕ × Bool × ℕ} (h : ReflTransGen (Passes w) x y) : ∃ n, Steps w n x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head h _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, h, hn⟩

theorem reflTransGen_of_steps {y : ℕ × Bool × ℕ} : ∀ {n : ℕ} {x}, Steps w n x y →
    ReflTransGen (Passes w) x y
  | 0, _, rfl => .refl
  | _ + 1, _, ⟨_, h, h'⟩ => .head h (reflTransGen_of_steps h')

/-- A strand does not turn back. -/
theorem not_steps_turn (hw : IsSliced w b t) : ∀ (n : ℕ) {x : ℕ × Bool × ℕ},
    x.2.2 < lineLength w t x.1 → ¬ Steps w n x (turn x)
  | 0, x, _, h => by simpa [turn] using congrArg (fun x => x.2.1) h
  | 1, x, hx, h => by
    obtain ⟨_, ⟨i, s, e, hs, rfl, rfl⟩, h⟩ := h
    have he : e.2 < simpleEnds s e.1 := by rwa [simpleEnds_eq_lineLength hw hs]
    exact simpleThrough_ne s he (by simpa [turn] using congrArg Prod.snd h)
  | n + 2, x, hx, h => by
    obtain ⟨y, hy, h⟩ := h
    obtain ⟨z, hz, h⟩ := h.exists_last
    have hy' := hy.turn hw hx
    have hz' := (reflTransGen_turn hw hy'.1 (reflTransGen_of_steps hz)).1
    have h' := (h.turn hw hz').2
    rw [turn_turn] at h'
    obtain rfl : y = turn z := passes_unique hy h'
    exact not_steps_turn hw n hy'.1 (by rwa [turn_turn])

/-- No end point is matched with itself. -/
theorem ne_of_isMatched (hw : IsSliced w b t) (hp : IsEndPoint b t p) (h : IsMatched w p q) : p ≠ q := by
  rintro rfl
  obtain ⟨n, hn⟩ := exists_steps (isMatched_iff.1 h)
  exact not_steps_turn hw n (start_lt hw hp) hn

/-! ### Single rows -/

/-- An end point of a diagram with one row as an end of the row. -/
def toEnd : ℕ ⊕ ℕ → Bool × ℕ :=
  Sum.elim (fun t => (false, t)) fun t => (true, t)

theorem toEnd_injective : Function.Injective toEnd := by
  rintro (a | a) (b | b) h <;> simp_all [toEnd]

/-- In a diagram with one row the matching is that of the strands of the row. -/
theorem isMatched_row (s : List Elementary) : IsMatched [s] p q ↔ simpleThrough s (toEnd p) = toEnd q := by
  have h1 : Passes [s] (start [s] p)
      (if (simpleThrough s (toEnd p)).1 then 0 else 0 + 1, simpleThrough s (toEnd p)) :=
    ⟨0, s, toEnd p, rfl, by cases p <;> simp [start, toEnd], rfl⟩
  have h2 : ∀ q, simpleThrough s (toEnd p) = toEnd q → IsMatched [s] p q := fun q h => by
    refine isMatched_iff.2 (.single ?_)
    convert h1 using 1
    rw [h]
    cases q <;> simp [start, turn, toEnd]
  refine ⟨fun h => ?_, h2 q⟩
  obtain ⟨q', hq'⟩ : ∃ q', simpleThrough s (toEnd p) = toEnd q' := by
    obtain ⟨c, a⟩ := simpleThrough s (toEnd p)
    cases c
    exacts [⟨.inl a, rfl⟩, ⟨.inr a, rfl⟩]
  rw [hq', isMatched_unique h (h2 q' hq')]

/-- The end points counted from one on. -/
def succPoint : ℕ ⊕ ℕ → ℕ ⊕ ℕ := Sum.map (· + 1) (· + 1)

/-- The row of the piece `e` with `i` vertical strands on its left and `r` on its right. -/
def pieceRow (i : ℕ) (e : Elementary) (r : ℕ) : List Elementary :=
  List.replicate i .id ++ e :: List.replicate r .id

theorem simpleThrough_pieceRow (i : ℕ) (e : Elementary) (r : ℕ) (c : Bool) {a : ℕ}
    (ha : a < i + e.ends c + r) : simpleThrough (pieceRow i e r) (c, a) =
      if a < i then (!c, a)
      else if a < i + e.ends c then ((e.through (c, a - i)).1, i + (e.through (c, a - i)).2)
      else (!c, a - e.ends c + e.ends (!c)) := by
  split_ifs with h1 h2
  · exact simpleThrough_replicate_left _ _ _ _ h1
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h1)
    rw [pieceRow, simpleThrough_replicate_right, simpleThrough, if_pos (by simpa using h2)]
    simp
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h2)
    rw [pieceRow, add_assoc, simpleThrough_replicate_right,
      simpleThrough_cons_replicate _ _ _ _ (by omega)]
    simp only [Prod.mk.injEq, true_and]
    omega

/-- Value.  The one-manifold of a crossing. -/
theorem isMatched_crossing (i r : ℕ) (hp : IsEndPoint (i + 2 + r) (i + 2 + r) p) :
    (IsMatched [pieceRow i .crossPos r] p q ↔
        succPoint q = BorderedKnot.crossingArcs (i + 1) (succPoint p)) ∧
      (IsMatched [pieceRow i .crossNeg r] p q ↔
        succPoint q = BorderedKnot.crossingArcs (i + 1) (succPoint p)) := by
  constructor <;> rw [isMatched_row] <;> rcases p with a | a
  all_goals
    have ha : a < i + 2 + r := hp
    simp only [toEnd, Sum.elim_inl, Sum.elim_inr]
    rw [simpleThrough_pieceRow i _ r _ (by simpa [Elementary.ends] using ha)]
    rcases q with b | b <;>
      simp only [succPoint, BorderedKnot.crossingArcs, Elementary.ends, Elementary.through,
        Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Equiv.swap_apply_def] <;> grind

/-- Value.  The one-manifold of a maximum. -/
theorem isMatched_maximum (i r : ℕ) (hp : IsEndPoint (i + 2 + r) (i + r) p) :
    IsMatched [pieceRow i .max r] p q ↔
      succPoint q = BorderedKnot.maximumArcs (i + 1) (succPoint p) := by
  rw [isMatched_row]
  rcases p with a | a
  all_goals
    first
    | have ha : a < i + 2 + r := hp
      simp only [toEnd, Sum.elim_inl]
      rw [simpleThrough_pieceRow i _ r _ (by simpa [Elementary.ends] using ha)]
    | have ha : a < i + r := hp
      simp only [toEnd, Sum.elim_inr]
      rw [simpleThrough_pieceRow i _ r _ (by simpa [Elementary.ends] using ha)]
    rcases q with b | b <;>
      simp only [succPoint, BorderedKnot.maximumArcs, BorderedKnot.shiftUp, Elementary.ends,
        Elementary.through, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr] <;> grind

/-- Value.  The one-manifold of a minimum. -/
theorem isMatched_minimum (i r : ℕ) (hp : IsEndPoint (i + r) (i + 2 + r) p) :
    IsMatched [pieceRow i .min r] p q ↔
      succPoint q = BorderedKnot.minimumArcs (i + 1) (succPoint p) := by
  rw [isMatched_row]
  rcases p with a | a
  all_goals
    first
    | have ha : a < i + r := hp
      simp only [toEnd, Sum.elim_inl]
      rw [simpleThrough_pieceRow i _ r _ (by simpa [Elementary.ends] using ha)]
    | have ha : a < i + 2 + r := hp
      simp only [toEnd, Sum.elim_inr]
      rw [simpleThrough_pieceRow i _ r _ (by simpa [Elementary.ends] using ha)]
    rcases q with b | b <;>
      simp only [succPoint, BorderedKnot.minimumArcs, BorderedKnot.shiftUp, Elementary.ends,
        Elementary.through, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr] <;> grind

/-- Value.  A diagram without rows has vertical strands. -/
theorem isMatched_nil : IsMatched [] p q ↔ q = p.swap := by
  have h : IsMatched [] p p.swap := by cases p <;> exact .refl
  exact ⟨fun h' => isMatched_unique h' h, fun h' => h' ▸ h⟩

/-! ### One diagram on top of another -/

/-- The strands of the upper diagram `v`, followed in both diagrams together. -/
theorem reflTransGen_upper {x y : ℕ × Bool × ℕ} (h : ReflTransGen (Passes v) x y) :
    ReflTransGen (Passes (v ++ w)) x y :=
  ReflTransGen.lift id (fun _ _ h => h.append_right w) _ _ h

/-- The strands of the lower diagram `w`, followed in both diagrams together. -/
theorem reflTransGen_lower {x y : ℕ × Bool × ℕ} (h : ReflTransGen (Passes w) x y) :
    ReflTransGen (Passes (v ++ w)) (v.length + x.1, x.2) (v.length + y.1, y.2) :=
  ReflTransGen.lift (fun x : ℕ × Bool × ℕ => (v.length + x.1, x.2)) (fun _ _ h => h.append_left v) _ _ h

/-- A strand of the upper diagram `v` that runs to a point of the middle line and the strand of the
lower diagram `w` that goes on there make up a strand of both diagrams together. -/
theorem isMatched_append_through {a c d : ℕ} (hv : IsMatched v (.inr a) (.inl c))
    (hw : IsMatched w (.inr c) (.inl d)) : IsMatched (v ++ w) (.inr a) (.inl d) := by
  have := (reflTransGen_upper (w := w) hv).trans (reflTransGen_lower (v := v) hw)
  simpa [IsMatched] using this

/-- A strand of the lower diagram `w` that runs up to the middle line turns in the upper diagram `v`
and comes down through `w`. -/
theorem isMatched_append_turn {a c d e : ℕ} (hw : IsMatched w (.inl a) (.inr c))
    (hv : IsMatched v (.inl c) (.inl d)) (hw' : IsMatched w (.inr d) (.inl e)) :
    IsMatched (v ++ w) (.inl a) (.inl e) := by
  have := ((reflTransGen_lower (v := v) hw).trans (reflTransGen_upper (w := w) hv)).trans
    (reflTransGen_lower (v := v) hw')
  simpa [IsMatched] using this

/-- Example.  In the zig-zag of a maximum and a minimum the bottom point is joined to the top
point. -/
theorem isMatched_zigzag : IsMatched [[.id, .max], [.min, .id]] (.inl 0) (.inr 0) := by
  have h1 : Passes [[.id, .max], [.min, .id]] (2, true, 0) (1, true, 2) :=
    ⟨1, _, (false, 0), rfl, rfl, by decide⟩
  have h2 : Passes [[.id, .max], [.min, .id]] (1, true, 2) (1, false, 1) :=
    ⟨0, _, (false, 2), rfl, rfl, by decide⟩
  have h3 : Passes [[.id, .max], [.min, .id]] (1, false, 1) (1, true, 0) :=
    ⟨1, _, (true, 1), rfl, rfl, by decide⟩
  have h4 : Passes [[.id, .max], [.min, .id]] (1, true, 0) (0, true, 0) :=
    ⟨0, _, (false, 0), rfl, rfl, by decide⟩
  exact .head h1 (.head h2 (.head h3 (.single h4)))

end Published2.OneManifold.Sanity
