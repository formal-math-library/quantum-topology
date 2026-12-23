/-
The coloured tangle diagram of a braid word.
-/
import Canon.Lemmas.Links3.Braid.Row
import Canon.Published3.Braid.Ends
import Canon.Published3.Tangle.SlicedTangle

/-!
# The tangle diagram of a braid word

A word in the generators of the braid group and their inverses is drawn from the bottom to the top,
one crossing of neighbouring strands for each letter, on a row of coloured and directed ends.  The
picture is a sliced diagram without cups, caps and coupons.

## Main definitions

* `Published3.braidLetterTangle`: the simple tangle of one letter.
* `Published3.braidDiagram`: the sliced diagram of a braid word.
-/

universe u v

namespace Published3

open Diagram.Layered Braid

variable {I : Type u} {K : Type v} {n : ℕ}

/-- The simple tangle of the letter `(i, b)` of a braid word on the row of ends `s`: the strands at
the places `i` and `i + 1` cross once, and all others are vertical.  For a generator, `b = true`,
the strand from the place `i`, which runs from the lower left to the upper right, passes over the
strand from the place `i + 1`; for the inverse of a generator, `b = false`, it passes under it.

See more: bar-natan-dancso-w-knotted-i p.7
Convention: the places and the generators are counted from 0, so that the letter `i` stands for the source's generator of index `i + 1`. -/
def braidLetterTangle (s : Fin n → TangleEnd I) (a : Fin (n - 1) × Bool) : SimpleTangle I K :=
  ((List.ofFn s).take a.1, Piece.cross (s ⟨a.1, by omega⟩) (s ⟨a.1 + 1, by omega⟩) a.2,
    (List.ofFn s).drop (a.1 + 2))

/-- The simple tangles of the letters of a braid word on the row of ends `s`, from the bottom to the
top: each letter is drawn on the row that the letters before it leave. -/
def braidTangles : List (Fin (n - 1) × Bool) → (Fin n → TangleEnd I) → List (SimpleTangle I K)
  | [], _ => []
  | a :: w, s => braidLetterTangle s a :: braidTangles w (s ∘ BraidGroup.adjSwap n a.1)

/-- The simple tangles of a braid word on the row of ends `s` lead from `s` to the row that the
permutation of the braid makes of it. -/
theorem isPath_braidTangles (bot top : K → List (TangleEnd I)) (w : List (Fin (n - 1) × Bool))
    (s : Fin n → TangleEnd I) :
    IsPath TangleEnd.flip bot top (List.ofFn s) (braidTangles w s)
      (List.ofFn (braidEnds (BraidGroup.mk n (FreeGroup.mk w)) s)) := by
  induction w generalizing s with
  | nil => simp [IsPath, braidTangles, braidEnds, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    have h := ih (s ∘ BraidGroup.adjSwap n a.1)
    rw [braidEnds, Function.comp_assoc, ← Equiv.Perm.coe_mul, ← BraidGroup.toPerm_mk_cons,
      ofFn_comp_adjSwap] at h
    exact ⟨ofFn_eq_take_append s a.1, h⟩

/-- The tangle diagram of a braid word on the row of ends `s`: the simple tangles of its letters,
stacked from the bottom to the top in the order of the word.

See more: bar-natan-dancso-w-knotted-i p.7 -/
def braidDiagram (bot top : K → List (TangleEnd I)) (w : List (Fin (n - 1) × Bool))
    (s : Fin n → TangleEnd I) :
    SlicedTangle bot top (List.ofFn s)
      (List.ofFn (braidEnds (BraidGroup.mk n (FreeGroup.mk w)) s)) :=
  ⟨braidTangles w s, isPath_braidTangles bot top w s⟩

end Published3
