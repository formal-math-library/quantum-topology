import Canon.Published2.BorderedKnot.WindingNumber

/-!
# Tests of the winding numbers of knot diagrams

* A round circle has winding number one inside if it runs counterclockwise, and minus one if it runs
  clockwise; a circle with a curl inside it winds twice around the curl.
* The number is constant on the regions, vanishes on the unbounded region, and drops by one from
  the left side of a strand to its right side.
-/

namespace Published2.BorderedKnot.WindingNumberSanity

open _root_.BorderedKnot Diagram

/-- Downward strands minus upward ones among the first `t`. -/
def wind (l : List Bool) (t : ℕ) : ℤ :=
  ((l.take t).count false : ℤ) - (l.take t).count true

@[simp] theorem wind_zero (l : List Bool) : wind l 0 = 0 := by simp [wind]

@[simp] theorem wind_cons_succ (x : Bool) (l : List Bool) (t : ℕ) :
    wind (x :: l) (t + 1) = (if x then -1 else 1) + wind l t := by
  cases x <;> simp [wind] <;> ring

theorem eq_of_orientedRow_id : ∀ {s : List Elementary} {t b : List Bool},
    s.countP (fun e => e ≠ Elementary.id) = 0 → Sliced.orientedRow s t b = true → t = b
  | [], [], [], _, _ => rfl
  | Elementary.id :: s, x :: t, y :: b, hs, h => by
    simp only [Sliced.orientedRow, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, eq_of_orientedRow_id (by simpa using hs) h.2]
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h => by simp [Sliced.orientedRow] at h
  | Elementary.id :: s, [], _, _, h | Elementary.id :: s, _ :: _, [], _, h => by
    simp [Sliced.orientedRow] at h
  | Elementary.crossPos :: s, _, _, hs, _ | Elementary.crossNeg :: s, _, _, hs, _
  | Elementary.max :: s, _, _, hs, _ | Elementary.min :: s, _, _, hs, _ => by simp at hs

theorem pieceIndex_id (s : List Elementary) :
    pieceIndex (Elementary.id :: s) = pieceIndex s + 1 := by
  simp [pieceIndex, List.findIdx_cons]

theorem pieceKind_id (s : List Elementary) : pieceKind (Elementary.id :: s) = pieceKind s := by
  simp [pieceKind]

theorem mergeInterval_succ (c n : ℕ) :
    mergeInterval (c + 1 + 1) (n + 1) = mergeInterval (c + 1) n + 1 := by
  unfold mergeInterval
  split_ifs <;> omega

theorem piece_of_ne {e : Elementary} (s : List Elementary) (he : e ≠ Elementary.id) :
    pieceIndex (e :: s) = 1 ∧ pieceKind (e :: s) = e := by
  simp [pieceIndex, pieceKind, List.findIdx_cons, he]

theorem mergeInterval_one (n : ℕ) : mergeInterval 1 0 = 0 ∧ mergeInterval 1 (n + 2) = n := by
  unfold mergeInterval
  split_ifs <;> omega

/-- The winding numbers on the two sides of a row. -/
theorem wind_row : ∀ {s : List Elementary} {t b : List Bool},
    s.countP (fun e => e ≠ Elementary.id) = 1 → Sliced.orientedRow s t b = true →
    ∀ n, n ≠ pieceIndex s →
      match pieceKind s with
      | .max => wind b n = wind t (mergeInterval (pieceIndex s) n)
      | .min => wind t n = wind b (mergeInterval (pieceIndex s) n)
      | _ => wind t n = wind b n
  | [], _, _, hs, _ => by simp at hs
  | Elementary.id :: s, x :: t, y :: b, hs, h => fun n hn => by
    simp only [Sliced.orientedRow, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [pieceKind_id, pieceIndex_id]
    rw [pieceIndex_id] at hn
    obtain ⟨c, hc⟩ : ∃ c, pieceIndex s = c + 1 := ⟨_, rfl⟩
    cases n with
    | zero => cases pieceKind s <;> simp [mergeInterval, hc]
    | succ n =>
      have ih := wind_row (by simpa using hs) h n (by simpa using hn)
      rw [hc] at ih ⊢
      cases hk : pieceKind s <;> simp only [hk] at ih ⊢ <;>
        simp only [mergeInterval_succ, wind_cons_succ, ih]
  | Elementary.crossPos :: s, x₀ :: x₁ :: t, y₀ :: y₁ :: b, hs, h
  | Elementary.crossNeg :: s, x₀ :: x₁ :: t, y₀ :: y₁ :: b, hs, h => fun n hn => by
    simp only [Sliced.orientedRow, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    obtain rfl := eq_of_orientedRow_id (by simpa using hs) h
    rw [(piece_of_ne s (by decide)).1] at hn
    rw [(piece_of_ne s (by decide)).2]
    match n, hn with
    | 0, _ => simp
    | n + 2, _ => simp [add_left_comm]
  | Elementary.max :: s, t, y₀ :: y₁ :: b, hs, h => fun n hn => by
    simp only [Sliced.orientedRow, Bool.and_eq_true, bne_iff_ne] at h
    obtain rfl := eq_of_orientedRow_id (by simpa using hs) h.2
    rw [(piece_of_ne s (by decide)).1] at hn ⊢
    rw [(piece_of_ne s (by decide)).2]
    match n, hn with
    | 0, _ => simp [(mergeInterval_one 0).1]
    | n + 2, _ => cases y₀ <;> cases y₁ <;> simp_all [(mergeInterval_one n).2]
  | Elementary.min :: s, x₀ :: x₁ :: t, b, hs, h => fun n hn => by
    simp only [Sliced.orientedRow, Bool.and_eq_true, bne_iff_ne] at h
    obtain rfl := eq_of_orientedRow_id (by simpa using hs) h.2
    rw [(piece_of_ne s (by decide)).1] at hn ⊢
    rw [(piece_of_ne s (by decide)).2]
    match n, hn with
    | 0, _ => simp [(mergeInterval_one 0).1]
    | n + 2, _ => cases x₀ <;> cases x₁ <;> simp_all [(mergeInterval_one n).2]
  | Elementary.id :: _, [], _, _, h | Elementary.id :: _, _ :: _, [], _, h
  | Elementary.crossPos :: _, [], _, _, h | Elementary.crossPos :: _, [_], _, _, h
  | Elementary.crossPos :: _, _ :: _ :: _, [], _, h
  | Elementary.crossPos :: _, _ :: _ :: _, [_], _, h
  | Elementary.crossNeg :: _, [], _, _, h | Elementary.crossNeg :: _, [_], _, _, h
  | Elementary.crossNeg :: _, _ :: _ :: _, [], _, h
  | Elementary.crossNeg :: _, _ :: _ :: _, [_], _, h
  | Elementary.max :: _, _, [], _, h | Elementary.max :: _, _, [_], _, h
  | Elementary.min :: _, [], _, _, h | Elementary.min :: _, [_], _, _, h => by
    simp [Sliced.orientedRow] at h

theorem orientedRow_layer : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    Sliced.IsOrientation w o → ∀ j < w.length,
      Sliced.orientedRow (Sliced.layer w j) (o.getD j []) (o.getD (j + 1) []) = true
  | _ :: _, _ :: _ :: _, h, 0, _ => h.1
  | _ :: _, _ :: _ :: _, h, j + 1, hj => orientedRow_layer h.2 j (by simpa using hj)
  | _ :: _, [], h, _, _ | _ :: _, [_], h, _, _ => h.elim

/-- The winding number is the same on intervals that bound the same region. -/
theorem windingNumber_eq_of_isGlued {D : MarkedSlicedDiagram} {p q : D.LineInterval}
    (h : D.IsGlued p q) : windingNumber D p.1.1 p.1.2 = windingNumber D q.1.1 q.1.2 := by
  obtain ⟨⟨j, a⟩, hp⟩ := p
  obtain ⟨⟨k, b⟩, hq⟩ := q
  obtain ⟨hj, hk, t, ht, h⟩ := h
  simp only at hj hk ht h ⊢
  subst hk
  have hs : (Sliced.layer D.word j).countP (fun e => e ≠ Elementary.id) = 1 :=
    D.closed.2 _ (by simp [Sliced.layer, hj])
  have hw := wind_row hs (orientedRow_layer D.oriented j hj) t ht
  change wind _ a = wind _ b
  cases hk : pieceKind (Sliced.layer D.word j) <;> simp only [hk] at h hw <;>
    rw [h.1, h.2, hw]

theorem total_eq (s : List Elementary) (t b : List Bool) (h : Sliced.orientedRow s t b = true) :
    (t.count false : ℤ) - t.count true = b.count false - b.count true := by
  fun_induction Sliced.orientedRow s t b with
  | case1 => rfl
  | case7 => simp at h
  | case2 s x t y b ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    have := ih h
    cases x <;> simp <;> omega
  | case3 s x₀ x₁ t y₀ y₁ b ih | case4 s x₀ x₁ t y₀ y₁ b ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    have := ih h
    cases x₀ <;> cases x₁ <;> simp <;> omega
  | case5 s t y₀ y₁ b ih =>
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    have := ih h.2
    have := h.1
    cases y₀ <;> cases y₁ <;> simp_all
  | case6 s x₀ x₁ t b ih =>
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    have := ih h.2
    have := h.1
    cases x₀ <;> cases x₁ <;> simp_all

theorem eq_nil_of_orientedRow (s : List Elementary) (t b : List Bool)
    (h : Sliced.orientedRow s t b = true) (hs : simpleEnds s true = 0) : t = [] := by
  fun_induction Sliced.orientedRow s t b with
  | case1 => rfl
  | case7 => simp at h
  | case5 s t y₀ y₁ b ih =>
    simp only [Bool.and_eq_true] at h
    exact ih h.2 (Nat.eq_zero_of_add_eq_zero_left hs)
  | case2 | case3 | case4 | case6 =>
    exact absurd (Nat.eq_zero_of_add_eq_zero_right hs) (by decide)

theorem length_dir : ∀ {w : List (List Elementary)} {o : List (List Bool)},
    Sliced.IsOrientation w o → o.length = w.length + 1
  | [], [_], _ => rfl
  | _ :: _, _ :: _ :: _, h => congrArg (· + 1) (length_dir h.2)
  | [], [], h | [], _ :: _ :: _, h | _ :: _, [], h | _ :: _, [_], h => h.elim

/-- As many strands of a line run upwards as downwards. -/
theorem total_line (D : MarkedSlicedDiagram) (j : ℕ) :
    ((D.dir.getD j []).count false : ℤ) - (D.dir.getD j []).count true = 0 := by
  induction j with
  | zero =>
    obtain ⟨w, o, hw, ho, h1⟩ := D
    match w, o, ho with
    | [], _, _ => exact absurd h1 (by decide)
    | s :: w, t :: b :: o, ho =>
      obtain rfl := eq_nil_of_orientedRow s t b ho.1 hw.1.1
      rfl
  | succ j ih =>
    by_cases hj : j < D.word.length
    · rw [← total_eq _ _ _ (orientedRow_layer D.oriented j hj), ih]
    · have h0 : D.dir.length ≤ j + 1 := by
        rw [length_dir D.oriented]
        omega
      simp [List.getElem?_eq_none h0]

/-- The diagram does not wind about the points of the unbounded region to its left and to its
right. -/
theorem windingNumber_outside (D : MarkedSlicedDiagram) (j t : ℕ)
    (ht : t = 0 ∨ (D.dir.getD j []).length ≤ t) : windingNumber D j t = 0 := by
  obtain rfl | ht := ht
  · simp [windingNumber]
  · rw [windingNumber, List.take_of_length_le ht, total_line]

/-- The winding number to the right of a strand is smaller by one than that to its left if the
strand runs upwards, and greater by one if it runs downwards. -/
theorem windingNumber_succ (D : MarkedSlicedDiagram) (j t : ℕ)
    (ht : t < (D.dir.getD j []).length) :
    windingNumber D j (t + 1) = windingNumber D j t + if (D.dir.getD j [])[t] then -1 else 1 := by
  simp only [windingNumber, List.take_add_one, List.getElem?_eq_getElem ht, List.count_append]
  cases (D.dir.getD j [])[t] <;> simp <;> ring

/-- A round circle, directed downwards or upwards on its left side, winds once about its centre,
counterclockwise or clockwise. -/
theorem windingNumber_circle (x : Bool) : ∃ D : MarkedSlicedDiagram,
    D.word = [[.max], [.min]] ∧ D.dir = [[], [x, !x], []] ∧
      windingNumber D 1 1 = if x then -1 else 1 :=
  ⟨⟨_, _, by decide, by cases x <;> decide, by decide⟩, rfl, rfl, by cases x <;> decide⟩

/-- The closure of a braid with two strands and one crossing winds twice about the axis. -/
theorem windingNumber_closedBraid : ∃ D : MarkedSlicedDiagram,
    D.word = [[.max], [.id, .max, .id], [.crossPos, .id, .id], [.id, .min, .id], [.min]] ∧
      windingNumber D 2 1 = 1 ∧ windingNumber D 2 2 = 2 ∧ windingNumber D 2 3 = 1 :=
  ⟨⟨_, [[], [false, true], [false, false, true, true], [false, false, true, true], [false, true],
    []], by decide, by decide, by decide⟩, rfl, by decide, by decide, by decide⟩

end Published2.BorderedKnot.WindingNumberSanity
