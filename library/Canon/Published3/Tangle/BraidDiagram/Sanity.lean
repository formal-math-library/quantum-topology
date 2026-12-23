/-
Tests for the tangle diagram of a braid word.
-/
import Canon.Published3.Tangle.BraidDiagram
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for the tangle diagram of a braid word

* On the row `p, q, r, t` the second generator is one crossing of `q` and `r`, with `q` over,
  between the vertical strands `p` and `t` (`letter_four`), and its inverse is the other crossing.
* The diagram has one simple tangle for each letter (`length_braidDiagram`), and the diagram of a
  product is the diagram of the second factor on top of that of the first one
  (`braidDiagram_append`).
* The relations of the braid group are moves of regular isotopy: `σ₁ σ₁⁻¹` is a second Reidemeister
  move (`step_inv`), `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` a third one (`step_braid`), and `σ₁ σ₃ = σ₃ σ₁` exchanges
  the heights of two crossings (`step_comm`).
-/

namespace Published3.BraidDiagramSanity

open Diagram.Layered Braid

universe u v

variable {I : Type u} {K : Type v} {n : ℕ} (bot top : K → List (TangleEnd I))

/-- The second generator on four strands: the second strand passes over the third one. -/
theorem letter_four (p q r t : TangleEnd I) :
    (braidLetterTangle ![p, q, r, t] (1, true) : SimpleTangle I K) =
        ([p], Piece.cross q r true, [t]) ∧
      (braidLetterTangle ![p, q, r, t] (1, false) : SimpleTangle I K) =
        ([p], Piece.cross q r false, [t]) :=
  ⟨rfl, rfl⟩

/-- The diagram of a braid word has one simple tangle for each letter. -/
theorem length_braidDiagram (w : List (Fin (n - 1) × Bool)) (s : Fin n → TangleEnd I) :
    (braidDiagram bot top w s).1.length = w.length := by
  change (braidTangles w s).length = _
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => simp [braidTangles, ih]

/-- The diagram of a product of two words is the diagram of the second one, on the row that the
first one leaves, stacked on top of that of the first one. -/
theorem braidDiagram_append (w w' : List (Fin (n - 1) × Bool)) (s : Fin n → TangleEnd I) :
    (braidDiagram bot top (w ++ w') s).1 = (braidDiagram bot top w s).1 ++
      (braidDiagram bot top w' (braidEnds (BraidGroup.mk n (FreeGroup.mk w)) s)).1 := by
  change braidTangles (w ++ w') s = braidTangles w s ++ braidTangles w' _
  induction w generalizing s with
  | nil => simp [braidTangles, braidEnds, ← FreeGroup.one_eq_mk]
  | cons a w ih =>
    simp only [List.cons_append, braidTangles, ih, braidEnds, BraidGroup.toPerm_mk_cons,
      Equiv.Perm.coe_mul, Function.comp_assoc]

/-- The diagram of `σ₁ σ₁⁻¹` on two strands becomes two vertical strands by a second Reidemeister
move. -/
theorem step_inv (x y : TangleEnd I) :
    Step TangleEnd.flip bot top (braidDiagram bot top (n := 2) [(0, true), (0, false)] ![x, y]).1
      [] :=
  ⟨[], [], [([], Piece.cross x y true, []), ([], Piece.cross y x false, [])], [], [], [],
    .inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, true, rfl, rfl⟩))))), rfl, rfl⟩

/-- The diagrams of `σ₁ σ₂ σ₁` and `σ₂ σ₁ σ₂` on three strands differ by a third Reidemeister
move. -/
theorem step_braid (x y z : TangleEnd I) :
    Step TangleEnd.flip bot top
      (braidDiagram bot top (n := 3) [(0, true), (1, true), (0, true)] ![x, y, z]).1
      (braidDiagram bot top (n := 3) [(1, true), (0, true), (1, true)] ![x, y, z]).1 :=
  ⟨[], [], _, _, [], [],
    .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, z, true, rfl, rfl⟩)))))), rfl, rfl⟩

/-- The diagrams of `σ₁ σ₃` and `σ₃ σ₁` on four strands differ by the order of the heights of their
two crossings. -/
theorem step_comm (x y z t : TangleEnd I) :
    Step TangleEnd.flip bot top
      (braidDiagram bot top (n := 4) [(0, true), (2, true)] ![x, y, z, t]).1
      (braidDiagram bot top (n := 4) [(2, true), (0, true)] ![x, y, z, t]).1 :=
  ⟨[], [], _, _, [], [],
    .inl ⟨Piece.cross x y true, Piece.cross z t true, [], rfl, rfl⟩, rfl, rfl⟩

end Published3.BraidDiagramSanity
