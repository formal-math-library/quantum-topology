import Canon.Topology.Knot.BottomTangle.Hopf.Rows

namespace BottomTangleDiagram

variable {n : ℕ}

/-- A fundamental tangle read as a diagram piece keeps its arity. -/
theorem arity_inl (t : FundamentalTangle) :
    DiagramPiece.arity (m := n) (Sum.inl t) = t.arity := rfl

/-- The rows of a diagram read as diagram pieces have the same top widths. -/
theorem map_tops (rs : List (List FundamentalTangle)) :
    (rs.map (List.map (Sum.inl (β := Fin n × Bool)))).map
        (fun r => (r.map fun t => (DiagramPiece.arity t).1).sum) =
      rs.map fun r => (r.map fun t => t.arity.1).sum := by
  simp [Function.comp_def, arity_inl]

/-- The rows of a diagram read as diagram pieces have the same bottom widths. -/
theorem map_bots (rs : List (List FundamentalTangle)) :
    (rs.map (List.map (Sum.inl (β := Fin n × Bool)))).map
        (fun r => (r.map fun t => (DiagramPiece.arity t).2).sum) =
      rs.map fun r => (r.map fun t => t.arity.2).sum := by
  simp [Function.comp_def, arity_inl]

end BottomTangleDiagram

namespace FundamentalTangle

/-- The endpoints on side `b` of a piece: bottom ones if `b`, top ones otherwise. -/
def sideWidth (b : Bool) (t : FundamentalTangle) : ℕ := if b then t.arity.2 else t.arity.1

/-- Position `p` on side `b` of a row, counted from the left, lies on the piece it is found on:
piece `idx`, endpoint `e`, with the top and bottom widths of the pieces before it. -/
theorem locate_of_getElem (r : List FundamentalTangle) (b : Bool) (idx e j o₁ o₂ : ℕ)
    (hidx : idx < r.length) (he : e < sideWidth b r[idx]) :
    locate r (((r.take idx).map (sideWidth b)).sum + e) b j o₁ o₂ =
      some (j + idx, r[idx], e, o₁ + ((r.take idx).map (·.arity.1)).sum,
        o₂ + ((r.take idx).map (·.arity.2)).sum) := by
  induction r generalizing idx j o₁ o₂ with
  | nil => simp at hidx
  | cons t r ih =>
    rcases idx with _ | idx
    · simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero,
        List.getElem_cons_zero] at he ⊢
      simp only [locate]
      rw [if_pos (by simpa [sideWidth] using he)]
    · simp only [List.length_cons] at hidx
      simp only [List.getElem_cons_succ] at he ⊢
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, locate]
      rw [if_neg (by simp only [sideWidth] at *; omega)]
      have := ih idx (j + 1) (o₁ + t.arity.1) (o₂ + t.arity.2) (by omega) he
      rw [show sideWidth b t + (List.map (sideWidth b) (List.take idx r)).sum + e -
        (if b = true then t.arity.2 else t.arity.1) =
          (List.map (sideWidth b) (List.take idx r)).sum + e by simp [sideWidth]; omega, this]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, trivial, trivial, ?_, ?_⟩ <;> omega

/-- What `locate` finds is a piece of the row, at an endpoint of it on side `b`, with the top and
bottom widths of the pieces before it. -/
theorem exists_of_locate (r : List FundamentalTangle) (b : Bool) (p j o₁ o₂ : ℕ)
    (j' : ℕ) (t : FundamentalTangle) (e o₁' o₂' : ℕ)
    (h : locate r p b j o₁ o₂ = some (j', t, e, o₁', o₂')) :
    ∃ idx, ∃ hidx : idx < r.length, r[idx] = t ∧ e < sideWidth b t ∧
      p = ((r.take idx).map (sideWidth b)).sum + e ∧ j' = j + idx ∧
      o₁' = o₁ + ((r.take idx).map (·.arity.1)).sum ∧
      o₂' = o₂ + ((r.take idx).map (·.arity.2)).sum := by
  induction r generalizing p j o₁ o₂ with
  | nil => simp [locate] at h
  | cons t₀ r ih =>
    simp only [locate] at h
    by_cases hp : p < sideWidth b t₀
    · simp only [sideWidth] at hp
      simp only [hp, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨0, by simp, rfl, by simpa [sideWidth] using hp, by simp, by simp, by simp, by simp⟩
    · simp only [sideWidth] at hp
      simp only [hp, if_false] at h
      obtain ⟨idx, hidx, h1, h2, h3, h4, h5, h6⟩ := ih _ _ _ _ h
      refine ⟨idx + 1, by simpa using hidx, by simpa using h1, h2, ?_, ?_, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        simp only [sideWidth] at hp ⊢
        omega
      · omega
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        omega

/-- `locate` from the left end of a row, at an endpoint `e` on side `b` of piece `idx`. -/
theorem locate_at (r : List FundamentalTangle) (b : Bool) (idx e : ℕ) (hidx : idx < r.length)
    (he : e < sideWidth b r[idx]) (q : ℕ) (hq : q = ((r.take idx).map (sideWidth b)).sum + e) :
    locate r q b 0 0 0 = some (idx, r[idx], e, ((r.take idx).map (·.arity.1)).sum,
      ((r.take idx).map (·.arity.2)).sum) := by
  subst hq
  simpa using locate_of_getElem r b idx e 0 0 0 hidx he

/-- Bottom widths, counted by `sideWidth true`. -/
theorem map_sideWidth_true (l : List FundamentalTangle) :
    l.map (sideWidth true) = l.map (·.arity.2) := rfl

/-- Top widths, counted by `sideWidth false`. -/
theorem map_sideWidth_false (l : List FundamentalTangle) :
    l.map (sideWidth false) = l.map (·.arity.1) := rfl

end FundamentalTangle

namespace DiagramPiece

variable {m : ℕ}

/-- In a row of vertical lines, position `p` lies on line `p`. -/
theorem locate_replicate_vertical (w p : ℕ) (b : Bool) (j o₁ o₂ : ℕ) (hp : p < w) :
    FundamentalTangle.locate (List.replicate w .vertical) p b j o₁ o₂ =
      some (j + p, .vertical, 0, o₁ + p, o₂ + p) := by
  induction w generalizing p j o₁ o₂ with
  | zero => omega
  | succ w ih =>
    rcases p with _ | p
    · cases b <;> simp [List.replicate_succ, FundamentalTangle.locate, FundamentalTangle.arity]
    · simp only [List.replicate_succ, FundamentalTangle.locate, FundamentalTangle.arity, ite_self,
        show ¬ (p + 1 < 1) by omega, if_false, Nat.add_sub_cancel]
      rw [ih p _ _ _ (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-- In a row of minima, top position `p` lies on minimum `p / 2`, at its end `p % 2`. -/
theorem locate_replicate_localMin (w p : ℕ) (j o₁ o₂ : ℕ) (hp : p < 2 * w) :
    FundamentalTangle.locate (List.replicate w .localMin) p false j o₁ o₂ =
      some (j + p / 2, .localMin, p % 2, o₁ + 2 * (p / 2), o₂) := by
  induction w generalizing p j o₁ o₂ with
  | zero => omega
  | succ w ih =>
    simp only [List.replicate_succ, FundamentalTangle.locate, FundamentalTangle.arity,
      Bool.false_eq_true, if_false]
    by_cases hp2 : p < 2
    · rw [if_pos hp2]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega
    · rw [if_neg hp2, ih (p - 2) _ _ _ (by omega)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

end DiagramPiece

namespace BottomTangleDiagram

variable {n : ℕ}

open DiagramPiece

/-- The bead row of the caps for component `i`: `2i` lines, the bead `(i, ↓)`, then
`2(n - i) - 1` lines. -/
def capRow (i : Fin n) : List (DiagramPiece n) :=
  List.replicate (2 * (i : ℕ)) (.inl .vertical) ++
    .inr (i, true) :: List.replicate (2 * (n - (i : ℕ)) - 1) (.inl .vertical)

/-- A bead row read with beads as lines is a row of `2n` lines. -/
theorem capRow_map (i : Fin n) :
    (capRow i).map (Sum.elim id fun _ => FundamentalTangle.vertical) =
      List.replicate (2 * n) FundamentalTangle.vertical := by
  simp only [capRow, List.map_append, List.map_replicate, List.map_cons, Sum.elim_inl,
    Sum.elim_inr, id]
  rw [← List.replicate_succ, ← List.replicate_add]
  congr 1
  omega

/-- The only bead of the bead row of `i` stands at position `2i`. -/
theorem capRow_getD_getRight (i : Fin n) (p : ℕ) :
    ((capRow i).getD p (.inl .vertical)).getRight? =
      if p = 2 * (i : ℕ) then some (i, true) else none := by
  unfold capRow
  rw [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy p (2 * (i : ℕ)) with h | h | h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate, if_pos h,
      if_neg h.ne]
    rfl
  · subst h
    rw [List.getElem?_append_right (by simp)]
    simp
  · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * (i : ℕ) + 1 + q := ⟨p - (2 * (i : ℕ) + 1), by omega⟩
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      show 2 * (i : ℕ) + 1 + q - 2 * (i : ℕ) = q + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_replicate, if_neg (show 2 * (i : ℕ) + 1 + q ≠ 2 * (i : ℕ) by omega)]
    split_ifs <;> rfl

/-- The bead row of `i` holds its bead at position `2i` and lines elsewhere. -/
theorem capRow_getD (i : Fin n) (p : ℕ) :
    (capRow i).getD p (.inl .vertical) =
      if p = 2 * (i : ℕ) then .inr (i, true) else .inl .vertical := by
  unfold capRow
  rw [List.getD_eq_getElem?_getD]
  rcases lt_trichotomy p (2 * (i : ℕ)) with h | h | h
  · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate, if_pos h,
      if_neg h.ne]
    rfl
  · subst h
    rw [List.getElem?_append_right (by simp)]
    simp
  · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * (i : ℕ) + 1 + q := ⟨p - (2 * (i : ℕ) + 1), by omega⟩
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      show 2 * (i : ℕ) + 1 + q - 2 * (i : ℕ) = q + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_replicate, if_neg (show 2 * (i : ℕ) + 1 + q ≠ 2 * (i : ℕ) by omega)]
    split_ifs <;> rfl

/-- A state whose next segment crosses a piece of the diagram itself: going down above one of
its rows, or going up below one of them. -/
def IsInside (D : BottomTangleDiagram n) (x : ℕ × ℕ × Bool) : Prop :=
  (x.2.2 = false ∧ x.1 < D.rows.length) ∨ (x.2.2 = true ∧ 0 < x.1 ∧ x.1 ≤ D.rows.length)

/-- The piece of the diagram that the segment from `x` crosses, if any. -/
def pieceAt (D : BottomTangleDiagram n) (x : ℕ × ℕ × Bool) : Option FundamentalTangle :=
  (FundamentalTangle.locate (D.rows.getD (if x.2.2 then x.1 - 1 else x.1) []) x.2.1 x.2.2 0 0
    0).map (·.2.1)

/-- The piece crossed going up from below row `ℓ`. -/
theorem pieceAt_up (D : BottomTangleDiagram n) (ℓ p : ℕ) : pieceAt D (ℓ + 1, p, true) =
    (FundamentalTangle.locate (D.rows.getD ℓ []) p true 0 0 0).map (·.2.1) := rfl

/-- The piece crossed going down from above row `ℓ`. -/
theorem pieceAt_down (D : BottomTangleDiagram n) (ℓ p : ℕ) : pieceAt D (ℓ, p, false) =
    (FundamentalTangle.locate (D.rows.getD ℓ []) p false 0 0 0).map (·.2.1) := rfl

/-- A bead row has `2n` segments. -/
theorem segments_capRow (i : Fin n) :
    ((capRow i).map fun t => (t.arity.1 + t.arity.2) / 2).sum = 2 * n := by
  simp [capRow, List.sum_replicate, DiagramPiece.arity, FundamentalTangle.arity]
  omega

/-- The state `x` turned round. -/
def flip (x : ℕ × ℕ × Bool) : ℕ × ℕ × Bool := (x.1, x.2.1, !x.2.2)

/-- Turning round twice changes nothing. -/
theorem flip_flip (x : ℕ × ℕ × Bool) : flip (flip x) = x := by
  simp [flip]

/-- Where the inside walk of component `i` starts: at the bottom endpoint `2i + 1`, going up. -/
def wstart (D : BottomTangleDiagram n) (i : Fin n) : ℕ × ℕ × Bool :=
  (D.rows.length, 2 * (i : ℕ) + 1, true)

/-- The direction of `x` turned round. -/
theorem flip_dir (x : ℕ × ℕ × Bool) : (flip x).2.2 = !x.2.2 := rfl

/-- A position found by `locate` lies within the row's width on that side. -/
theorem _root_.FundamentalTangle.lt_of_locate (r : List FundamentalTangle) (b : Bool)
    (p j o₁ o₂ : ℕ) (res : ℕ × FundamentalTangle × ℕ × ℕ × ℕ)
    (h : FundamentalTangle.locate r p b j o₁ o₂ = some res) :
    p < (r.map (FundamentalTangle.sideWidth b)).sum := by
  induction r generalizing p j o₁ o₂ with
  | nil => simp [FundamentalTangle.locate] at h
  | cons t r ih =>
    have hw : FundamentalTangle.sideWidth b t = if b then t.arity.2 else t.arity.1 := rfl
    simp only [FundamentalTangle.locate] at h
    simp only [List.map_cons, List.sum_cons, hw]
    generalize (if b = true then t.arity.2 else t.arity.1) = w at h ⊢
    split_ifs at h with hp
    · omega
    · have := ih _ _ _ _ h
      omega

/-- The top width of row `ℓ` of the diagram. -/
def topW (D : BottomTangleDiagram n) (ℓ : ℕ) : ℕ := ((D.rows.getD ℓ []).map (·.arity.1)).sum

/-- The bottom width of row `ℓ` of the diagram. -/
def botW (D : BottomTangleDiagram n) (ℓ : ℕ) : ℕ := ((D.rows.getD ℓ []).map (·.arity.2)).sum

/-- The inside states at which a segment can start: the top endpoints of each row, going down,
and its bottom endpoints, going up. -/
def darts (D : BottomTangleDiagram n) : Finset (ℕ × ℕ × Bool) :=
  (Finset.range D.rows.length).biUnion fun ℓ =>
    ((Finset.range (topW D ℓ)).image fun p => (ℓ, p, false)) ∪
      (Finset.range (botW D ℓ)).image fun p => (ℓ + 1, p, true)

/-- A sum over the indices of a list is the sum over its entries. -/
theorem sum_range_getD {α : Type*} (rs : List α) (d : α) (g : α → ℕ) :
    ∑ ℓ ∈ Finset.range rs.length, g (rs.getD ℓ d) = (rs.map g).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    ring

/-- Each fundamental tangle has an even number of endpoints. -/
theorem arity_even (t : FundamentalTangle) :
    t.arity.1 + t.arity.2 = 2 * ((t.arity.1 + t.arity.2) / 2) := by
  cases t <;> rfl

/-- The endpoints of the rows, top and bottom, are twice their segments. -/
theorem sum_widths (rs : List (List FundamentalTangle)) :
    (rs.map fun r => (r.map (·.arity.1)).sum + (r.map (·.arity.2)).sum).sum =
      2 * (rs.flatten.map fun t => (t.arity.1 + t.arity.2) / 2).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append,
      ih, Nat.mul_add]
    congr 1
    induction r with
    | nil => simp
    | cons t r ih' =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add, ← ih']
      have := arity_even t
      omega

/-- A position within the row's width on that side is found by `locate`. -/
theorem _root_.FundamentalTangle.locate_isSome (r : List FundamentalTangle) (b : Bool)
    (p j o₁ o₂ : ℕ) (hp : p < (r.map (FundamentalTangle.sideWidth b)).sum) :
    (FundamentalTangle.locate r p b j o₁ o₂).isSome := by
  induction r generalizing p j o₁ o₂ with
  | nil => simp at hp
  | cons t r ih =>
    have hw : FundamentalTangle.sideWidth b t = if b then t.arity.2 else t.arity.1 := rfl
    simp only [FundamentalTangle.locate]
    simp only [List.map_cons, List.sum_cons, hw] at hp
    generalize (if b = true then t.arity.2 else t.arity.1) = w at hp ⊢
    split_ifs with h
    · rfl
    · exact ih _ _ _ _ (by omega)

/-- The darts going down: the top endpoints of the rows. -/
theorem mem_darts_down (D : BottomTangleDiagram n) (ℓ p : ℕ) :
    (ℓ, p, false) ∈ darts D ↔ ℓ < D.rows.length ∧ p < topW D ℓ := by
  simp only [darts, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, ⟨q, hq, h⟩ | ⟨q, hq, h⟩⟩ <;> simp only [Prod.mk.injEq] at h
    · obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨ha, hq⟩
    · simp at h
  · rintro ⟨h1, h2⟩
    exact ⟨ℓ, h1, Or.inl ⟨p, h2, rfl⟩⟩

/-- The darts going up: the bottom endpoints of the rows. -/
theorem mem_darts_up (D : BottomTangleDiagram n) (ℓ p : ℕ) :
    (ℓ + 1, p, true) ∈ darts D ↔ ℓ < D.rows.length ∧ p < botW D ℓ := by
  simp only [darts, Finset.mem_biUnion, Finset.mem_range, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, ⟨q, hq, h⟩ | ⟨q, hq, h⟩⟩ <;> simp only [Prod.mk.injEq] at h
    · simp at h
    · obtain ⟨h1, rfl, -⟩ := h
      obtain rfl : a = ℓ := by omega
      exact ⟨ha, hq⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ℓ, h1, Or.inr ⟨p, h2, rfl⟩⟩

/-- No dart goes up from the top. -/
theorem not_mem_darts_zero (D : BottomTangleDiagram n) (p : ℕ) : (0, p, true) ∉ darts D := by
  simp [darts]

/-- Darts are inside states. -/
theorem darts_inside (D : BottomTangleDiagram n) (x : ℕ × ℕ × Bool) (hx : x ∈ darts D) :
    IsInside D x := by
  obtain ⟨ℓ, p, d⟩ := x
  cases d
  · exact Or.inl ⟨rfl, ((mem_darts_down D ℓ p).1 hx).1⟩
  · rcases ℓ with _ | ℓ
    · exact absurd hx (not_mem_darts_zero D p)
    · exact Or.inr ⟨rfl, Nat.succ_pos ℓ, ((mem_darts_up D ℓ p).1 hx).1⟩

/-- Row sums read at an index. -/
theorem getD_map_sum (rs : List (List FundamentalTangle)) (g : FundamentalTangle → ℕ) (j : ℕ) :
    (rs.map fun r => (r.map g).sum).getD j 0 = ((rs.getD j []).map g).sum := by
  induction rs generalizing j with
  | nil => simp
  | cons r rs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih j

/-- The top width of row `ℓ + 1` is the bottom width of row `ℓ`. -/
theorem topW_succ (D : BottomTangleDiagram n) (ℓ : ℕ) (h : ℓ + 1 < D.rows.length) :
    topW D (ℓ + 1) = botW D ℓ := by
  have := congrArg (fun l => l.getD (ℓ + 1) 0) D.widths
  rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_cons_succ, getD_map_sum,
    getD_map_sum] at this
  exact this

/-- The top width of the first row is `0`. -/
theorem topW_zero (D : BottomTangleDiagram n) (h : 0 < D.rows.length) : topW D 0 = 0 := by
  have := congrArg (fun l => l.getD 0 0) D.widths
  rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_cons_zero, getD_map_sum] at this
  exact this

/-- The bottom width of the last row is `2n`. -/
theorem botW_last (D : BottomTangleDiagram n) (ℓ : ℕ) (h : ℓ + 1 = D.rows.length) :
    botW D ℓ = 2 * n := by
  have := congrArg (fun l => l.getD (ℓ + 1) 0) D.widths
  rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_cons_succ, getD_map_sum] at this
  simp only [List.length_map, ← h, Nat.sub_self, List.getD_cons_zero] at this
  exact this.symm

/-- A dart at a vertical line of the diagram. -/
def VertAt (D : BottomTangleDiagram n) (x : ℕ × ℕ × Bool) : Prop :=
  ∃ j e o₁ o₂, FundamentalTangle.locate (D.rows.getD (if x.2.2 then x.1 - 1 else x.1) []) x.2.1
    x.2.2 0 0 0 = some (j, .vertical, e, o₁, o₂)

/-- A dart lies at a vertical line exactly when the piece it crosses is a vertical line. -/
theorem vertAt_iff (D : BottomTangleDiagram n) (x : ℕ × ℕ × Bool) :
    VertAt D x ↔ pieceAt D x = some .vertical := by
  unfold VertAt pieceAt
  constructor
  · rintro ⟨j, e, o₁, o₂, h⟩
    rw [h]
    rfl
  · intro h
    obtain ⟨⟨j, t, e, o₁, o₂⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    simp only at h2
    subst h2
    exact ⟨j, e, o₁, o₂, h1⟩

/-- The piece that `locate` finds does not depend on where its counters start. -/
theorem _root_.FundamentalTangle.locate_map_piece (r : List FundamentalTangle) (p : ℕ) (b : Bool)
    (j o₁ o₂ : ℕ) : (FundamentalTangle.locate r p b j o₁ o₂).map (·.2.1) =
      (FundamentalTangle.locate r p b 0 0 0).map (·.2.1) := by
  induction r generalizing p j o₁ o₂ with
  | nil => rfl
  | cons t r ih =>
    simp only [FundamentalTangle.locate]
    split_ifs <;> first | rfl | exact (ih _ _ _ _).trans (ih _ _ _ _).symm

/-- The positions on side `b` of a row whose piece is not a vertical line: as many as the
endpoints on side `b` of its pieces other than vertical lines. -/
theorem card_nv_row (r : List FundamentalTangle) (b : Bool) :
    ((Finset.range (r.map (FundamentalTangle.sideWidth b)).sum).filter fun p =>
      (FundamentalTangle.locate r p b 0 0 0).map (·.2.1) ≠ some .vertical).card =
    (r.map fun t => if t = .vertical then 0 else FundamentalTangle.sideWidth b t).sum := by
  induction r with
  | nil => simp
  | cons t r ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [List.map_cons, List.sum_cons, Finset.sum_range_add, List.map_cons, List.sum_cons, ← ih]
    have e : ∀ x, FundamentalTangle.locate (t :: r) x b 0 0 0 =
        if x < FundamentalTangle.sideWidth b t then some (0, t, x, 0, 0) else
          FundamentalTangle.locate r (x - FundamentalTangle.sideWidth b t) b (0 + 1)
            (0 + t.arity.1) (0 + t.arity.2) := fun x => rfl
    have h1 : ∀ x ∈ Finset.range (FundamentalTangle.sideWidth b t),
        (if (FundamentalTangle.locate (t :: r) x b 0 0 0).map (·.2.1) ≠ some .vertical then 1
          else 0) = if t = .vertical then 0 else 1 := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [e, if_pos hx]
      by_cases ht : t = .vertical <;> simp [ht]
    have h2 : ∀ x ∈ Finset.range (r.map (FundamentalTangle.sideWidth b)).sum,
        (if (FundamentalTangle.locate (t :: r) (FundamentalTangle.sideWidth b t + x) b 0 0 0).map
          (·.2.1) ≠ some .vertical then 1 else 0) =
        if (FundamentalTangle.locate r x b 0 0 0).map (·.2.1) ≠ some .vertical then 1 else 0 := by
      intro x _
      rw [e, if_neg (show ¬(FundamentalTangle.sideWidth b t + x < FundamentalTangle.sideWidth b t)
        by omega), Nat.add_sub_cancel_left, FundamentalTangle.locate_map_piece]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range]
    by_cases ht : t = .vertical <;> simp [ht]

/-- The endpoints, top and bottom, of the pieces other than vertical lines are twice their
segments. -/
theorem sum_widths_nv (rs : List (List FundamentalTangle)) :
    (rs.map fun r => (r.map fun t => if t = .vertical then 0 else t.arity.1).sum +
      (r.map fun t => if t = .vertical then 0 else t.arity.2).sum).sum =
      2 * (rs.flatten.map fun t =>
        if t = .vertical then 0 else (t.arity.1 + t.arity.2) / 2).sum := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append,
      ih, Nat.mul_add]
    congr 1
    induction r with
    | nil => simp
    | cons t r ih' =>
      simp only [List.map_cons, List.sum_cons]
      have : (if t = .vertical then 0 else t.arity.1) + (if t = .vertical then 0 else t.arity.2) =
          2 * (if t = .vertical then 0 else (t.arity.1 + t.arity.2) / 2) := by
        cases t <;> rfl
      omega

/-- The darts that cross a piece other than a vertical line. -/
def nvDarts (D : BottomTangleDiagram n) : Finset (ℕ × ℕ × Bool) :=
  (darts D).filter fun x => pieceAt D x ≠ some .vertical

/-- There are at most twice as many darts crossing pieces other than vertical lines as there are
segments of such pieces. -/
theorem card_nvDarts_le (D : BottomTangleDiagram n) :
    (nvDarts D).card ≤ 2 * (D.rows.flatten.map fun t =>
      if t = .vertical then 0 else (t.arity.1 + t.arity.2) / 2).sum := by
  have hsub : nvDarts D ⊆ (Finset.range D.rows.length).biUnion fun ℓ =>
      (((Finset.range (topW D ℓ)).filter fun p =>
        (FundamentalTangle.locate (D.rows.getD ℓ []) p false 0 0 0).map (·.2.1) ≠
          some .vertical).image fun p => (ℓ, p, false)) ∪
      (((Finset.range (botW D ℓ)).filter fun p =>
        (FundamentalTangle.locate (D.rows.getD ℓ []) p true 0 0 0).map (·.2.1) ≠
          some .vertical).image fun p => (ℓ + 1, p, true)) := by
    intro x hx
    simp only [nvDarts, Finset.mem_filter] at hx
    obtain ⟨hx, hnv⟩ := hx
    obtain ⟨ℓ, p, d⟩ := x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter]
    cases d
    · obtain ⟨hℓ, hp⟩ := (mem_darts_down D ℓ p).1 hx
      rw [pieceAt_down] at hnv
      exact ⟨ℓ, hℓ, Or.inl ⟨p, ⟨hp, hnv⟩, rfl⟩⟩
    · rcases ℓ with _ | ℓ
      · exact absurd hx (not_mem_darts_zero D p)
      obtain ⟨hℓ, hp⟩ := (mem_darts_up D ℓ p).1 hx
      rw [pieceAt_up] at hnv
      exact ⟨ℓ, hℓ, Or.inr ⟨p, ⟨hp, hnv⟩, rfl⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  refine (Finset.sum_le_sum fun ℓ _ => (Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le)).trans (le_of_eq ?_)
  have hrow : ∀ ℓ ∈ Finset.range D.rows.length,
      ((Finset.range (topW D ℓ)).filter fun p =>
        (FundamentalTangle.locate (D.rows.getD ℓ []) p false 0 0 0).map (·.2.1) ≠
          some .vertical).card +
      ((Finset.range (botW D ℓ)).filter fun p =>
        (FundamentalTangle.locate (D.rows.getD ℓ []) p true 0 0 0).map (·.2.1) ≠
          some .vertical).card =
      ((D.rows.getD ℓ []).map fun t => if t = .vertical then 0 else t.arity.1).sum +
        ((D.rows.getD ℓ []).map fun t => if t = .vertical then 0 else t.arity.2).sum := by
    intro ℓ _
    exact congrArg₂ (· + ·) (card_nv_row (D.rows.getD ℓ []) false)
      (card_nv_row (D.rows.getD ℓ []) true)
  rw [Finset.sum_congr rfl hrow, sum_range_getD D.rows [] (fun r =>
    (r.map fun t => if t = .vertical then 0 else t.arity.1).sum +
      (r.map fun t => if t = .vertical then 0 else t.arity.2).sum), sum_widths_nv]

end BottomTangleDiagram
