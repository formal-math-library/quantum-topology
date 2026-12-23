/-
Tests of the smoothings of a crossing, as sliced diagrams with four ends.
-/
import Canon.BarNatan.PlanarSmoothing
import Canon.Published3.Tangle.Components
import Canon.Published3.Tangle.CrossingSmoothing

/-!
# Tests of the smoothings of a crossing

The two sliced diagrams join the four ends as the two smoothings of a crossing in a disc do.
-/

namespace Published3.CrossingSmoothingSanity

open Diagram.Layered SlicedTangle

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- Value: the `A`-smoothing is drawn by two nested cups. -/
theorem word_false (x y : TangleEnd I) :
    (crossingSmoothing false x y : SlicedTangle bot top _ _).1 =
      [([], .cup x, []), ([x], .cup y, [x.flip])] :=
  rfl

/-- Value: the `B`-smoothing is drawn by two cups side by side. -/
theorem word_true (x y : TangleEnd I) :
    (crossingSmoothing true x y : SlicedTangle bot top _ _).1 =
      [([], .cup x, []), ([x, x.flip], .cup y, [])] :=
  rfl

/-- There are four ends. -/
theorem length_smoothingEnds (b : Bool) (x y : TangleEnd I) : (smoothingEnds b x y).length = 4 := by
  cases b <;> rfl

/-! ### The arcs -/

/-- Points joined by a strand lie on one component. -/
theorem mk_eq_mk {s t : List (TangleEnd I)} {T : SlicedTangle bot top s t} {u v : Point T}
    (h : Joined bot top T.1 (u.1, u.2) (v.1, v.2)) : (Quot.mk _ u : T.Component) = Quot.mk _ v :=
  Quot.sound h

/-- Two points do not lie on one component when a function that is constant along the strands
separates them. -/
theorem mk_ne_mk {s t : List (TangleEnd I)} {T : SlicedTangle bot top s t} (f : ℕ × ℕ → Bool)
    (hf : ∀ u v, Joined bot top T.1 u v → f u = f v) {u v : Point T}
    (h : f (u.1, u.2) ≠ f (v.1, v.2)) : (Quot.mk _ u : T.Component) ≠ Quot.mk _ v :=
  fun huv => h (congrArg (Quot.lift (fun u : Point T => f (u.1, u.2)) fun _ _ => hf _ _) huv)

/-- The strands of a diagram of two cups, the second of which stands between the strands `p` and
`q`. -/
theorem joined_iff {x y : TangleEnd I} {p q : List (TangleEnd I)} {u v : ℕ × ℕ} :
    Joined bot top [([], .cup x, []), (p, .cup y, q)] u v ↔
      (u = (1, 0) ∧ v = (1, 1)) ∨ (u = (2, p.length) ∧ v = (2, p.length + 1)) ∨
        (∃ i < p.length, u = (1, i) ∧ v = (2, i)) ∨
        ∃ i < q.length, u = (1, p.length + i) ∧ v = (2, p.length + 2 + i) := by
  constructor
  · rintro ⟨k, p', q', g, h, h'⟩
    match k with
    | 0 =>
      simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Piece.cup, Piece.cap, Piece.cross] at h'
      simp [h']
    | 1 =>
      simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp [Piece.cup, Piece.cap, Piece.cross, ElementaryTangle.bottom, ElementaryTangle.top,
        Piece.dom, Piece.cod] at h'
      rcases h' with h' | h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
      · exact Or.inr (Or.inl h')
    | k + 2 => simp at h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · exact ⟨0, [], [], _, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨x, rfl, rfl, rfl⟩)))⟩
    · exact ⟨1, p, q, _, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨y, rfl, rfl, rfl⟩)))⟩
    · exact ⟨1, p, q, _, rfl, Or.inl ⟨i, hi, rfl, rfl⟩⟩
    · exact ⟨1, p, q, _, rfl, Or.inr (Or.inl ⟨i, hi, rfl, rfl⟩)⟩

/-- The arc of the end number `i` of a smoothing, from the left and from `0`. -/
def arc (b : Bool) (x y : TangleEnd I) (i : Fin 4) :
    (crossingSmoothing b x y : SlicedTangle bot top _ _).Component :=
  endComponent _ (.inr (i.cast (length_smoothingEnds b x y).symm))

/-- The `A`-smoothing has one outer arc and one inner arc. -/
theorem arc_false (x y : TangleEnd I) :
    (arc false x y 0 : (crossingSmoothing false x y : SlicedTangle bot top _ _).Component) =
        arc false x y 3 ∧
      (arc false x y 1 : (crossingSmoothing false x y : SlicedTangle bot top _ _).Component) =
        arc false x y 2 ∧
      (arc false x y 0 : (crossingSmoothing false x y : SlicedTangle bot top _ _).Component) ≠
        arc false x y 1 := by
  refine ⟨?_, mk_eq_mk (joined_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
  · let T : SlicedTangle bot top [] _ := crossingSmoothing false x y
    have h1 : (Quot.mk _ (⟨(1 : Fin 3), (0 : Fin 2)⟩ : Point T) : T.Component) =
        Quot.mk _ ⟨(2 : Fin 3), (0 : Fin 4)⟩ :=
      mk_eq_mk (joined_iff.2 (Or.inr (Or.inr (Or.inl ⟨0, by simp, rfl, rfl⟩))))
    have h2 : (Quot.mk _ (⟨(1 : Fin 3), (0 : Fin 2)⟩ : Point T) : T.Component) =
        Quot.mk _ ⟨(1 : Fin 3), (1 : Fin 2)⟩ :=
      mk_eq_mk (joined_iff.2 (Or.inl ⟨rfl, rfl⟩))
    have h3 : (Quot.mk _ (⟨(1 : Fin 3), (1 : Fin 2)⟩ : Point T) : T.Component) =
        Quot.mk _ ⟨(2 : Fin 3), (3 : Fin 4)⟩ :=
      mk_eq_mk (joined_iff.2 (Or.inr (Or.inr (Or.inr ⟨0, by simp, rfl, rfl⟩))))
    exact h1.symm.trans (h2.trans h3)
  · refine mk_ne_mk (fun u => decide (u = (2, 1) ∨ u = (2, 2))) (fun u v h => ?_) ?_
    · rcases joined_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · rfl
      · rfl
      · obtain rfl : i = 0 := by simpa using hi
        rfl
      · obtain rfl : i = 0 := by simpa using hi
        rfl
    · change decide (((2 : ℕ), (0 : ℕ)) = (2, 1) ∨ ((2 : ℕ), (0 : ℕ)) = (2, 2)) ≠
        decide (((2 : ℕ), (1 : ℕ)) = (2, 1) ∨ ((2 : ℕ), (1 : ℕ)) = (2, 2))
      decide

/-- The `B`-smoothing has one arc on the left and one arc on the right. -/
theorem arc_true (x y : TangleEnd I) :
    (arc true x y 0 : (crossingSmoothing true x y : SlicedTangle bot top _ _).Component) =
        arc true x y 1 ∧
      (arc true x y 2 : (crossingSmoothing true x y : SlicedTangle bot top _ _).Component) =
        arc true x y 3 ∧
      (arc true x y 0 : (crossingSmoothing true x y : SlicedTangle bot top _ _).Component) ≠
        arc true x y 2 := by
  refine ⟨?_, mk_eq_mk (joined_iff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
  · let T : SlicedTangle bot top [] _ := crossingSmoothing true x y
    have h1 : (Quot.mk _ (⟨(1 : Fin 3), (0 : Fin 2)⟩ : Point T) : T.Component) =
        Quot.mk _ ⟨(2 : Fin 3), (0 : Fin 4)⟩ :=
      mk_eq_mk (joined_iff.2 (Or.inr (Or.inr (Or.inl ⟨0, by simp, rfl, rfl⟩))))
    have h2 : (Quot.mk _ (⟨(1 : Fin 3), (0 : Fin 2)⟩ : Point T) : T.Component) =
        Quot.mk _ ⟨(1 : Fin 3), (1 : Fin 2)⟩ :=
      mk_eq_mk (joined_iff.2 (Or.inl ⟨rfl, rfl⟩))
    have h3 : (Quot.mk _ (⟨(1 : Fin 3), (1 : Fin 2)⟩ : Point T) : T.Component) =
        Quot.mk _ ⟨(2 : Fin 3), (1 : Fin 4)⟩ :=
      mk_eq_mk (joined_iff.2 (Or.inr (Or.inr (Or.inl ⟨1, by simp [dualEnds], rfl, rfl⟩))))
    exact h1.symm.trans (h2.trans h3)
  · refine mk_ne_mk (fun u => decide (u = (2, 2) ∨ u = (2, 3))) (fun u v h => ?_) ?_
    · rcases joined_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
      · rfl
      · rfl
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by
          have : i < 2 := hi
          omega
        · rfl
        · rfl
      · exact absurd hi (by simp)
    · change decide (((2 : ℕ), (0 : ℕ)) = (2, 2) ∨ ((2 : ℕ), (0 : ℕ)) = (2, 3)) ≠
        decide (((2 : ℕ), (2 : ℕ)) = (2, 2) ∨ ((2 : ℕ), (2 : ℕ)) = (2, 3))
      decide

/-- The sliced smoothings join the four ends as the official smoothings of a crossing do: the ends
with the numbers `i` and `j`, from the left and from `0`, lie on one arc exactly when they are equal
or joined by `BarNatan.crossingSmoothing`, which numbers the ends counterclockwise, here from the
same end of the strand that passes under. -/
theorem endComponent_eq_iff (b : Bool) (x y : TangleEnd I) (h : (smoothingEnds b x y).length = 4)
    (i j : Fin 4) :
    endComponent (crossingSmoothing b x y : SlicedTangle bot top _ _) (.inr (i.cast h.symm)) =
        endComponent (crossingSmoothing b x y) (.inr (j.cast h.symm)) ↔
      i = j ∨ (BarNatan.crossingSmoothing true b).pair (-i) = -j := by
  change (arc b x y i : (crossingSmoothing b x y : SlicedTangle bot top _ _).Component) =
    arc b x y j ↔ _
  cases b
  · have h : ∀ i j : Fin 4, (i = j ∨ (BarNatan.crossingSmoothing true false).pair (-i) = -j) ↔
        (i = 1 ∨ i = 2 ↔ j = 1 ∨ j = 2) := by decide
    rw [h]
    obtain ⟨h1, h2, h3⟩ := arc_false (bot := bot) (top := top) x y
    fin_cases i <;> fin_cases j <;> simp [← h1, ← h2, h3, h3.symm]
  · have h : ∀ i j : Fin 4, (i = j ∨ (BarNatan.crossingSmoothing true true).pair (-i) = -j) ↔
        (i = 0 ∨ i = 1 ↔ j = 0 ∨ j = 1) := by decide
    rw [h]
    obtain ⟨h1, h2, h3⟩ := arc_true (bot := bot) (top := top) x y
    fin_cases i <;> fin_cases j <;> simp [← h1, ← h2, h3, h3.symm]

/-! ### Colours and directions -/

/-- The four ends of a crossing whose strands have the ends `u` and `o`, of which `u` belongs to the
lower strand, are those of its `A`-smoothing exactly when `u` and `o` have one colour and are both
directed towards the crossing or both away from it. -/
theorem smoothingEnds_false_eq_iff (u o : TangleEnd I) :
    (∃ x y, smoothingEnds false x y = [u, o, u.flip, o.flip]) ↔ o = u := by
  constructor
  · rintro ⟨x, y, h⟩
    simp only [smoothingEnds, Bool.false_eq_true, if_false, List.cons.injEq] at h
    have := congrArg TangleEnd.flip h.2.2.1
    rw [TangleEnd.flip_flip, TangleEnd.flip_flip] at this
    exact h.2.1.symm.trans this
  · rintro rfl
    exact ⟨o, o, rfl⟩

/-- The four ends of such a crossing are those of its `B`-smoothing exactly when `u` and `o` have
one colour and one of them is directed towards the crossing and the other one away from it.  So
exactly one smoothing respects the directions of a crossing of two strands of one colour. -/
theorem smoothingEnds_true_eq_iff (u o : TangleEnd I) :
    (∃ x y, smoothingEnds true x y = [u, o, u.flip, o.flip]) ↔ o = u.flip := by
  constructor
  · rintro ⟨x, y, h⟩
    simp only [smoothingEnds, if_true, List.cons.injEq] at h
    rw [← h.2.1, h.1]
  · rintro rfl
    exact ⟨u, u.flip, rfl⟩

end Published3.CrossingSmoothingSanity
