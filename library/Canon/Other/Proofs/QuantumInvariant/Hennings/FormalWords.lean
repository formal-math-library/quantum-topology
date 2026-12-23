import Canon.Other.Proofs.Knot.Tangle.StrandTrace
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
import Mathlib.Algebra.DirectSum.Module

/-!
# Tensors of formal words on numbered pieces of strand

Operations on a tensor power of a tensor algebra, one factor for each piece of strand: writing a
letter at one end of a word, starting a word, splicing two words, and multiplying the letters of
a word read cyclically from a chosen one.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.BeadCalculus

open SlicedTangle SlicedTangle.StrandTrace

variable (k : Type*) {H : Type*} [CommRing k] [Ring H] [Algebra k H]

/-- A bead put on a piece at a point of the line: an upward strand has been extended at its end,
so the bead is written first; a downward one at its beginning, so the bead is written last. -/
def putBead {n : ℕ} (i : Fin n) (upward : Bool) :
    TensorAlgebra k H →ₗ[k] Module.End k (⨂[k] _ : Fin n, TensorAlgebra k H) :=
  (PiTensorProduct.mapMultilinear k (fun _ : Fin n => TensorAlgebra k H)
      fun _ => TensorAlgebra k H).toLinearMap (fun _ => LinearMap.id) i ∘ₗ
    if upward then LinearMap.mul k (TensorAlgebra k H)
    else (LinearMap.mul k (TensorAlgebra k H)).flip

/-- A new piece, with the last number, carrying the word `w`. -/
def appendPiece {n : ℕ} (w : TensorAlgebra k H) :
    (⨂[k] _ : Fin n, TensorAlgebra k H) →ₗ[k] ⨂[k] _ : Fin (n + 1), TensorAlgebra k H :=
  (PiTensorProduct.reindex k (fun _ : Fin n ⊕ Fin 1 =>
      TensorAlgebra k H) finSumFinEquiv).toLinearMap
    ∘ₗ (PiTensorProduct.tmulEquiv k (TensorAlgebra k H)).toLinearMap
    ∘ₗ (TensorProduct.mk k (⨂[k] _ : Fin n, TensorAlgebra k H)
        (⨂[k] _ : Fin 1, TensorAlgebra k H)).flip (PiTensorProduct.tprod k fun _ => w)

/-- The pieces `i` and `j` become one piece with a bead `c` between them, at the place of `i`:
`word j * c * word i` if `i` ends here (`upward`), and `word i * c * word j` if `i` starts here. -/
def joinPieces {n : ℕ} (i j : Fin (n + 1)) (h : i ≠ j) (upward : Bool) (c : TensorAlgebra k H) :
    (⨂[k] _ : Fin (n + 1), TensorAlgebra k H) →ₗ[k] ⨂[k] _ : Fin n, TensorAlgebra k H :=
  TensorProduct.lift
      ((putBead k (absorb i j h i) upward ∘ₗ
        if upward then (LinearMap.mul k (TensorAlgebra k H)).flip c
        else LinearMap.mul k (TensorAlgebra k H) c).flip) ∘ₗ
    (TensorProduct.map LinearMap.id
      (PiTensorProduct.subsingletonEquiv (PUnit.unit : PUnit.{1})).toLinearMap) ∘ₗ
    (PiTensorProduct.tmulEquiv k (TensorAlgebra k H)).symm.toLinearMap ∘ₗ
    (PiTensorProduct.reindex k (fun _ : Fin (n + 1) => TensorAlgebra k H)
      ((finSuccEquiv' j).trans (Equiv.optionEquivSumPUnit (Fin n)))).toLinearMap

/-- The same words, the number of pieces being written differently. -/
def recount {n m : ℕ} (h : n = m) :
    (⨂[k] _ : Fin n, TensorAlgebra k H) →ₗ[k] ⨂[k] _ : Fin m, TensorAlgebra k H :=
  (PiTensorProduct.reindex k (fun _ : Fin n => TensorAlgebra k H) (finCongr h)).toLinearMap

variable {k}

/-- Multiplies the letters of a formal word, starting the reading at the letter number `b`
(counted cyclically from `0`). -/
def readFrom (b : ℕ) : TensorAlgebra k H →ₗ[k] H :=
  DirectSum.toModule k ℕ H
      (fun n => (TensorAlgebra.lift k (LinearMap.id : H →ₗ[k] H)).toLinearMap ∘ₗ
        TensorPower.toTensorAlgebra ∘ₗ
          (PiTensorProduct.reindex k (fun _ : Fin n => H)
            ((finRotate n) ^ b).symm).toLinearMap) ∘ₗ
    TensorAlgebra.toDirectSum.toLinearMap

end Canon.BeadCalculus

end
