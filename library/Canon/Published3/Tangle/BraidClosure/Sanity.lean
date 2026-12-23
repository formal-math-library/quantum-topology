import Canon.Published3.Tangle.BraidClosure
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Sliced

/-!
# Tests of the sliced diagram of a closed braid

The number of simple tangles; the diagram of the closure of `σ₁` on two strands, simple tangle by
simple tangle; and the comparison with the diagram code of a closed braid.
-/

namespace Published3.BraidClosureSanity

open Diagram Diagram.Layered Braid

universe u v

variable {I : Type u} {K : Type v} {n : ℕ} (bot top : K → List (TangleEnd I))

/-- The diagram has a cup and a cap for each strand and a crossing for each letter. -/
theorem length_closedBraidDiagram (w : List (Fin (n - 1) × Bool)) (s : Fin n → TangleEnd I)
    (hs : braidEnds (BraidGroup.mk n (FreeGroup.mk w)) s = s) :
    (closedBraidDiagram bot top w s hs).1.length = n + w.length + n := by
  have h1 : ∀ s : List (TangleEnd I), (SlicedTangle.cupsWord (K := K) s).length = s.length :=
    fun s => by induction s <;> simp_all [SlicedTangle.cupsWord]
  have h2 : ∀ s : List (TangleEnd I), (SlicedTangle.capsWord (K := K) s).length = s.length :=
    fun s => by induction s <;> simp_all [SlicedTangle.capsWord]
  have h3 : ∀ (w : List (Fin (n - 1) × Bool)) (s : Fin n → TangleEnd I),
      (braidTangles (K := K) w s).length = w.length :=
    fun w => by induction w <;> simp_all [braidTangles]
  simp [closedBraidDiagram, SlicedTangle.rightClosure, SlicedTangle.partialRightClosure,
    SlicedTangle.comp, SlicedTangle.copy, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight,
    SlicedTangle.nestedCups, SlicedTangle.nestedCaps, braidDiagram, dualEnds, h1, h2, h3,
    add_assoc]

/-- The closure of `σ₁` on two strands that run upwards: two cups, the crossing in which the strand
from the lower left passes over, and two caps. -/
theorem closedBraidDiagram_generator :
    (closedBraidDiagram (n := 2) (Empty.elim : Empty → List (TangleEnd Unit)) Empty.elim
        [(0, true)] (fun _ => ((), true)) rfl).1 =
      [([], .cup ((), true), []), ([((), true)], .cup ((), true), [((), false)]),
        ([], .cross ((), true) ((), true) true, [((), false), ((), false)]),
        ([((), true)], .cap ((), false), [((), false)]), ([], .cap ((), false), [])] :=
  rfl

/-- A braid closes up with different colours when its permutation fixes the row of ends: the closure
of `σ₁²` has the colours `0` and `1`. -/
theorem closedBraidDiagram_pure :
    (closedBraidDiagram (n := 2) (Empty.elim : Empty → List (TangleEnd ℕ)) Empty.elim
        [(0, true), (0, true)] ![(0, true), (1, true)] (by decide)).1.map (fun l => l.2.1) =
      [.cup (0, true), .cup (1, true), .cross (0, true) (1, true) true,
        .cross (1, true) (0, true) true, .cap (1, false), .cap (0, false)] :=
  rfl

/-- The row of elementary pieces of a simple tangle: the elementary tangle between vertical
strands. -/
def row : SimpleTangle Unit Empty → List Elementary
  | (p, .inr (.inl _), q) => List.replicate p.length .id ++ .max :: List.replicate q.length .id
  | (p, .inr (.inr (.inl _)), q) =>
    List.replicate p.length .id ++ .min :: List.replicate q.length .id
  | (p, .inr (.inr (.inr (_, _, b))), q) =>
    List.replicate p.length .id ++
      (if b then .crossPos else .crossNeg) :: List.replicate q.length .id

/-- The link diagram drawn by the closure when all strands have the same colour and run upwards. Its
rows are listed from the top down. -/
def code (w : List (Fin (n - 1) × Bool)) : PD :=
  Sliced.toPD ((closedBraidDiagram (Empty.elim : Empty → List (TangleEnd Unit)) Empty.elim w
    (fun _ => ((), true)) rfl).1.map row).reverse

/-- The picture is the diagram of the closed braid, crossing by crossing, for the trefoil and for
the figure-eight knot, and the sign of a crossing matters. The code of a closed braid reads the word
from the top down, hence the reversed word. -/
theorem code_iso_closureDiagram :
    (code (n := 2) [(0, true), (0, true), (0, true)]).Iso
        (closureDiagram (n := 2) [(0, true), (0, true), (0, true)]) ∧
      (code (n := 3) [(0, true), (1, false), (0, true), (1, false)]).Iso
        (closureDiagram (n := 3) [(1, false), (0, true), (1, false), (0, true)]) ∧
      ¬ (code (n := 2) [(0, true)]).Iso (closureDiagram (n := 2) [(0, false)]) :=
  ⟨⟨by decide, (Equiv.refl (Fin 3) : _ ≃ _), fun _ => 3, by decide, by decide⟩,
    ⟨by decide, (Equiv.refl (Fin 4) : _ ≃ _), fun _ => 3, by decide, by decide⟩, by decide⟩

end Published3.BraidClosureSanity
