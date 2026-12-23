/-
Tests for the elementary moves between braid words.
-/
import Canon.Lemmas.Braid.Basic
import Canon.Published2.Braid.WordMove
import Mathlib.GroupTheory.Congruence.Basic

/-!
# Tests for the elementary moves between braid words

Two words represent the same braid exactly when a chain of moves, in both directions, joins them.
A single move is a small change: it keeps the length of a word or shortens it by two letters.
-/

namespace Published2.Braid.WordMoveSanity

open _root_.Braid

variable {n : ℕ}

/-- A move remains a move between longer words. -/
theorem append {w w' : List (Fin (n - 1) × Bool)} (h : IsWordMove w w')
    (u v : List (Fin (n - 1) × Bool)) : IsWordMove (u ++ w ++ v) (u ++ w' ++ v) := by
  cases h with
  | cancel u' v' i b => simpa using IsWordMove.cancel (u ++ u') (v' ++ v) i b
  | exchange u' v' h => simpa using IsWordMove.exchange (u ++ u') (v' ++ v) h
  | braid u' v' h => simpa using IsWordMove.braid (u ++ u') (v' ++ v) h

/-- A chain of moves remains one between longer words. -/
theorem eqvGen_append {w w' : List (Fin (n - 1) × Bool)} (h : Relation.EqvGen IsWordMove w w')
    (u v : List (Fin (n - 1) × Bool)) :
    Relation.EqvGen IsWordMove (u ++ w ++ v) (u ++ w' ++ v) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (append h u v)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Property. The two words of a move represent the same braid. -/
theorem mk_eq_mk {w w' : List (Fin (n - 1) × Bool)} (h : IsWordMove w w') :
    BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') := by
  cases h with
  | cancel u v i b =>
    exact congrArg _ (Quot.sound (by simp))
  | exchange u v h =>
    simp only [← FreeGroup.mul_mk, map_mul]
    congr 2
    exact BraidGroup.σ_comm h
  | braid u v h =>
    simp only [← FreeGroup.mul_mk, map_mul]
    congr 2
    exact BraidGroup.σ_braid h

/-- The congruence on words that the moves generate. -/
def con (n : ℕ) : Con (FreeMonoid (Fin (n - 1) × Bool)) where
  r w w' := Relation.EqvGen IsWordMove w.toList w'.toList
  iseqv := ⟨fun _ => .refl _, .symm _ _, .trans _ _ _⟩
  mul' {w x y z} h h' := .trans _ _ _ (by simpa using eqvGen_append h [] y.toList)
    (by simpa using eqvGen_append h' x.toList [])

/-- The class of a generator is invertible modulo the moves. -/
def letter (i : Fin (n - 1)) : (con n).Quotientˣ where
  val := (FreeMonoid.of (i, true) : FreeMonoid (Fin (n - 1) × Bool))
  inv := (FreeMonoid.of (i, false) : FreeMonoid (Fin (n - 1) × Bool))
  val_inv := (Con.eq _).2 (.rel _ _ (.cancel [] [] i true))
  inv_val := (Con.eq _).2 (.rel _ _ (.cancel [] [] i false))

/-- The homomorphism from the braid group to the classes of words modulo the moves. -/
def toWords (n : ℕ) : BraidGroup n →* (con n).Quotientˣ :=
  BraidGroup.lift letter (fun _ _ h => Units.ext ((Con.eq _).2 (.rel _ _ (.exchange [] [] h))))
    (fun _ _ h => Units.ext ((Con.eq _).2 (.rel _ _ (.braid [] [] h))))

/-- The homomorphism to the classes of words sends the braid of a word to its class. -/
theorem toWords_mk (w : List (Fin (n - 1) × Bool)) :
    (toWords n (BraidGroup.mk n (FreeGroup.mk w)) : (con n).Quotient) =
      (FreeMonoid.ofList w : FreeMonoid (Fin (n - 1) × Bool)) := by
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    have h : toWords n (BraidGroup.σ i) = letter i := BraidGroup.lift_σ _ _ _ _
    have hb : (toWords n (BraidGroup.mk n (FreeGroup.mk [(i, b)])) : (con n).Quotient) =
        (FreeMonoid.of (i, b) : FreeMonoid (Fin (n - 1) × Bool)) := by
      cases b with
      | true => exact congrArg Units.val h
      | false =>
        have h' : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h', map_inv, map_inv, BraidGroup.mk_of, h]
        rfl
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, Units.val_mul, ih, hb]
    rfl

/-- Property. Two words represent the same braid exactly when a chain of moves and of their
inverses joins them. -/
theorem mk_eq_mk_iff {w w' : List (Fin (n - 1) × Bool)} :
    BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w') ↔
      Relation.EqvGen IsWordMove w w' := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg (fun x => (toWords n x : (con n).Quotient)) h
    simp only [toWords_mk] at h'
    exact (Con.eq _).1 h'
  · induction h with
    | rel _ _ h => exact mk_eq_mk h
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Property. A move keeps the length of a word or shortens it by two letters. -/
theorem length_eq {w w' : List (Fin (n - 1) × Bool)} (h : IsWordMove w w') :
    w'.length = w.length ∨ w'.length + 2 = w.length := by
  cases h with
  | cancel => exact Or.inr (by simp [add_assoc])
  | exchange | braid => exact Or.inl (by simp)

/-- Example. The braid relation on three strands. -/
theorem isWordMove_three :
    IsWordMove (n := 3) [(0, true), (1, true), (0, true)] [(1, true), (0, true), (1, true)] :=
  IsWordMove.braid [] [] rfl

/-- Nonexample. A single letter is not removed. -/
theorem not_isWordMove_nil (a : Fin (n - 1) × Bool) : ¬ IsWordMove [a] [] := fun h => by
  have := length_eq h
  simp at this

end Published2.Braid.WordMoveSanity
