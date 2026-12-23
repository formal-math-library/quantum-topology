/-
Tests for the moves on trisection data.
-/
import Canon.Lemmas.Links2.TrisectionCode.Examples
import Canon.Lemmas.Links2.TrisectionCode.Faces
import Canon.Published2.TrisectionCode.Moves

/-!
# Tests for the moves on trisection data

Examples and counterexamples of bigons, two-point moves and handle slides; the numbers of crossings
before and after a move; and the effect of the moves on the words which the curves of one colour
read from their crossings with the curves of another colour.
-/

namespace Published2.TrisectionCode.MovesTest

open Trisection

attribute [local instance] lawfulBEq_sum

variable {g : ℕ} {D D' : Code g}

/-- The first two crossings of a curve that has been pushed over another one bound a bigon. -/
theorem isBigon_thrice : IsBigon thrice (.inl (0 : Fin 3)) (.inl (1 : Fin 3)) :=
  ⟨by decide, fun c i hi => ⟨[.inl (2 : Fin 3)], .inl (by revert c i; decide)⟩⟩

/-- The first and the third crossing have the same sign and bound no bigon. -/
theorem not_isBigon_thrice : ¬IsBigon thrice (.inl (0 : Fin 3)) (.inl (2 : Fin 3)) :=
  fun h => absurd h.1 (by decide)

/-- Crossings of opposite signs bound no bigon if they are neighbours on one of their two curves
only. -/
theorem not_isBigon_fourTimes : ¬IsBigon fourTimes (.inl (0 : Fin 4)) (.inl (1 : Fin 4)) :=
  fun h => by
    obtain ⟨l, hl | hl⟩ := h.2 1 0 (by decide)
    all_goals
      obtain ⟨n, hn, hl⟩ := List.isRotated_iff_mod.1 hl
      replace hl := congrArg (List.take 2) hl
      simp only [List.take_succ_cons, List.take_zero] at hl
      revert n
      decide

/-- Two crossings bound a bigon exactly when they are the corners of a region with two sides: from
the first one a segment of a curve leads to the second one; who turns left there comes back to the
first one along a segment of the other curve, and turns left into the first segment. -/
theorem isBigon_iff {x y : Crossing D} : IsBigon D x y ↔
    ∃ (c : Fin 3) (i i' : Fin g) (s : ℤˣ), IsSegment D c i s x y ∧
      IsSegment D (leftTurn D y c s).1 i' (leftTurn D y c s).2 y x ∧
        leftTurn D x (leftTurn D y c s).1 (leftTurn D y c s).2 = (c, s) :=
  isBigon_iff_exists_segments

/-- The two corners of a bigon play the same role. -/
theorem isBigon_comm {x y : Crossing D} : IsBigon D x y ↔ IsBigon D y x := by
  have key : ∀ {x y : Crossing D}, IsBigon D x y → IsBigon D y x := fun {x y} h => by
    refine ⟨by rw [h.1, neg_neg], fun c i hy => ?_⟩
    have hx : x ∈ crossings D c i := (mem_iff_of_forall_mem (x := x) (y := y) (fun c k hx => by
      obtain ⟨l, hl | hl⟩ := h.2 c k hx <;> exact hl.mem_iff.2 (by simp)) c i).1 hy
    exact (h.2 c i hx).imp fun l => Or.symm
  exact ⟨key, key⟩

/-- Pushing a part of one curve over the other one is a two-point move. -/
theorem isTwoPointMove_thrice : IsTwoPointMove thrice once :=
  .inl ⟨.inl (0 : Fin 3), .inl (1 : Fin 3), fun _ => .inl (2 : Fin 3), isBigon_thrice, by decide,
    by decide⟩

/-- A two-point move may be undone by a two-point move. -/
theorem isTwoPointMove_comm : IsTwoPointMove D D' ↔ IsTwoPointMove D' D :=
  or_comm

/-- A two-point move changes the number of crossings by two. -/
theorem card_of_isTwoPointMove (h : IsTwoPointMove D D') :
    Fintype.card (Crossing D) = Fintype.card (Crossing D') + 2 ∨
      Fintype.card (Crossing D') = Fintype.card (Crossing D) + 2 :=
  h.imp (·.card_crossing) (·.card_crossing)

/-- A two-point move does not change the word of any curve, up to conjugation. -/
theorem isConj_of_isTwoPointMove (h : IsTwoPointMove D D') {G : Type} [Group G] (c d : Fin 3)
    (a : Fin g → G) (l : Fin g) : IsConj (holonomy D c d a l) (holonomy D' c d a l) :=
  h.isConj_holonomy c d a l

/-- In the stabilising datum the curve `α₀` may be slid over the curve `α₁`. -/
theorem isHandleSlide_stabilising : IsHandleSlide Code.stabilising slidStabilising 0 0 1 :=
  ⟨by decide, 1, -1, [.inl (0 : Fin 2), .inr (.inr (0 : Fin 2))], [.inl (1 : Fin 2)],
    Sum.map (Fin.castLE (by decide)) id, fun _ => .inl (2 : Fin 3), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

/-- A slid curve runs on one side of the other curve, so that all curves that cross the latter from
right to left meet it first, and those that cross it from left to right meet the slid curve first,
or the other way round. -/
theorem isHandleSlide_beside_iff (s t : Bool) :
    IsHandleSlide towards (beside s t) 0 0 1 ↔ s = false ∧ t = true := by
  constructor
  · intro h
    obtain ⟨δ, ε, hd⟩ := h.exists_holonomy
    replace hd := fun d h l => (hd (Equiv.Perm (Fin 3))
      ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2] d h).1 l
    simp only [isConj_iff] at hd
    clear h
    revert δ ε s t
    decide
  · rintro ⟨rfl, rfl⟩
    exact ⟨by decide, 1, 1, [], [.inl (1 : Fin 4), .inl (3 : Fin 4), .inr (.inr (1 : Fin 2))],
      Sum.map (Fin.castLE (by decide)) (Sum.map id (Fin.castLE (by decide))),
      Sum.elim ![.inl (4 : Fin 6), .inl (4 : Fin 6), .inl (5 : Fin 6), .inl (5 : Fin 6)]
        (Sum.elim (fun x => x.elim0) fun _ => .inr (.inr (2 : Fin 3))), by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- A slid curve runs along the other curve forwards, or backwards with opposite signs. -/
theorem isHandleSlide_along_iff (s t : Bool) :
    IsHandleSlide across (along s t) 0 0 1 ↔ s = t := by
  constructor
  · intro h
    obtain ⟨δ, ε, hd⟩ := h.exists_holonomy
    replace hd := (hd (Equiv.Perm (Fin 3))
      ![Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1] 1 (by decide)).2.1
    simp only [isConj_iff] at hd
    clear h
    revert δ s t
    decide
  · rintro rfl
    refine ⟨by decide, if s then -1 else 1, 1, [],
      [.inl (0 : Fin 3), .inl (1 : Fin 3), .inl (2 : Fin 3)], Sum.map (Fin.castAdd 3) id,
      Sum.map (Fin.natAdd 3) id, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases s <;> decide

/-- A slide adds one crossing for each crossing on the curve that is slid over. -/
theorem card_of_isHandleSlide {c : Fin 3} {i j : Fin g} (h : IsHandleSlide D D' c i j) :
    Fintype.card (Crossing D') = Fintype.card (Crossing D) + (crossings D c j).length :=
  h.card_crossing

/-- No curve is slid over itself. -/
theorem not_isHandleSlide_self (c : Fin 3) (i : Fin g) : ¬IsHandleSlide D D' c i i :=
  fun h => h.1 rfl

/-- A slide of the curve `i` over the curve `j` changes the words of the curves of the other colours
by multiplying the letter of `j` by that of `i` or by its inverse. -/
theorem exists_nielsen_of_isHandleSlide {c : Fin 3} {i j : Fin g} (h : IsHandleSlide D D' c i j) :
    ∃ δ ε : ℤˣ, ∀ (G : Type) [Group G] (a : Fin g → G) (d : Fin 3), d ≠ c → ∀ l,
      IsConj (holonomy D' c d a l) (holonomy D c d (Function.update a j
        (if ε = 1 then a j * a i ^ (δ : ℤ) else a i ^ (δ : ℤ) * a j)) l) :=
  h.exists_holonomy.imp fun _ => Exists.imp fun _ h G _ a d hd => (h G a d hd).1

/-- The word of the slid curve is the product of its former word and the word of the other curve, or
its inverse, up to conjugations. The words of the other curves of the colour do not change. -/
theorem exists_mul_of_isHandleSlide {c : Fin 3} {i j : Fin g} (h : IsHandleSlide D D' c i j) :
    ∃ δ : ℤˣ, ∀ (G : Type) [Group G] (a : Fin g → G) (d : Fin 3), d ≠ c →
      (∃ p q, IsConj p (holonomy D d c a i) ∧ IsConj q (holonomy D d c a j) ∧
        IsConj (holonomy D' d c a i) (p * q ^ (δ : ℤ))) ∧
      ∀ k, k ≠ i → IsConj (holonomy D' d c a k) (holonomy D d c a k) :=
  h.exists_holonomy.imp fun _ ⟨_, h⟩ G _ a d hd => (h G a d hd).2

end Published2.TrisectionCode.MovesTest
