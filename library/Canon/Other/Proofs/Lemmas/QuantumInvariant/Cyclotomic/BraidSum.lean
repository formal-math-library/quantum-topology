import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidTerm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# The state sum of a closed braid in integral colours

The positions at the top of a word are coloured by the components of the closure. A closed state
has the same labels at the bottom as at the top, all in the boxes of the dimensions, and round
the axis each position carries the pivot `v ^ (-(N - 1 - 2 x))`, `v = A²`.

## Main definitions

* `Canon.BraidWord.closedSum`: the sum over the steps of the crossings, for given labels.
* `Canon.BraidWord.braidValue`: the state sum of the closed word.
* `Canon.BraidWord.cutValue`: the state sum cut at one position, with the label there fixed.
-/

noncomputable section

open Finset

namespace Canon.BraidWord

variable {R : Type*} [CommRing R] (A : Rˣ) {m : ℕ} {C : Type*} [Fintype C]

/-- The pivot of a position of dimension `N` in the label `x`. -/
def pivot (N : ℕ) (x : ℤ) : R := (((A ^ 2) ^ (-((N : ℤ) - 1 - 2 * x)) : Rˣ) : R)

/-- The sum of the terms of the states that return to the labels `x`. -/
def closedSum (w : BraidWord m) (c : Fin m → C) (n : C → ℕ) (x : Fin m → ℤ) : R :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin w.length => range (univ.sup n)),
    if afterLabels w k x = x then stateTerm A w k (fun p => (n (c p) : ℤ)) x else 0

/-- The labels in the boxes of the dimensions. -/
def colourBox (c : Fin m → C) (n : C → ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun p => Ico (0 : ℤ) (n (c p))

/-- The state sum of a closed word whose components have the dimensions `n`. -/
def braidValue (w : BraidWord m) (c : Fin m → C) (n : C → ℕ) : R :=
  ∑ x ∈ colourBox c n, (∏ q, pivot A (n (c q)) (x q)) * closedSum A w c n x

/-- The state sum cut at the position `p₀`, with the label `a` there. -/
def cutValue (w : BraidWord m) (c : Fin m → C) (n : C → ℕ) (p₀ : Fin m) (a : ℤ) : R :=
  ∑ x ∈ colourBox c n with x p₀ = a,
    (∏ q ∈ univ.erase p₀, pivot A (n (c q)) (x q)) * closedSum A w c n x

end Canon.BraidWord

end
