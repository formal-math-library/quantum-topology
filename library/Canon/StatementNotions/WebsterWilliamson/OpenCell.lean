import Canon.StatementNotions.WebsterWilliamson.BraidStack
import Canon.StatementNotions.WebsterWilliamson.OpenPart

/-!
# The open cells of the crossings of a closed braid

## Main definitions

* `WebsterWilliamson.braidStack.letter`: the equation of the complement of the open cell of a
  crossing.
* `WebsterWilliamson.braidStack.openCell`: the open cell.
-/

noncomputable section

namespace WebsterWilliamson

open QuotientStack

/-- The entry below the diagonal of the matrix of a crossing, as a semi-invariant function. It is
invertible on the open cell of the crossing. -/
def braidStack.letter {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Type) [CommRing k]
    (a : Fin w.length) : SemiInvariant (braidStack w k) :=
  ⟨fun _ _ _ ↦ entry a, fun _ _ _ _ _ _ f x ↦ (entry_mapPoint a f x).symm, fun _ _ _ g x ↦
    ⟨(entryUnit a g)⁻¹, by simp [entry_smul, mul_comm]⟩⟩

/-- The open cell of a crossing: the points where the entry below the diagonal of the matrix of the
crossing is invertible. -/
def braidStack.openCell {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Type) [CommRing k]
    (a : Fin w.length) : OpenPart (braidStack w k) :=
  ⟨fun A _ _ ↦ ⟨{x | IsUnit (entry a x)}, ((letter w k a).openPart.1 A).smul_mem'⟩,
    (letter w k a).openPart.2⟩

end WebsterWilliamson
