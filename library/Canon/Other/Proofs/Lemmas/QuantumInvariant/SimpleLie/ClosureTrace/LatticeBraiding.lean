import Canon.Other.Proofs.Braid.Basic
import Canon.Other.Proofs.Lemmas.Algebra.CompletedSeparation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LatticeModule
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.UniversalInvariant
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Mathlib.Data.Matrix.Block

/-!
# The braiding of lattice representations over formal series

For a family of lattice representations of `U_ℏ` the R-matrix series acts on the square of their
sum by a matrix of series. Followed by the flip and put on neighbouring positions it gives the
matrices of a braid word, whose trace against `K_2ρ` on chosen colours is the coloured trace.

## Main definitions

* `Canon.FormalQuantumGroup.sumAction`: the sum of the representations on the symbols.
* `Canon.FormalQuantumGroup.braidingMatrix`: the flip after the R-matrix.
* `Canon.FormalQuantumGroup.colouredTrace`: the trace of a word against `K_2ρ` on the colours.
-/

noncomputable section

open Matrix

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I} {c : k} {d : I → kˣ}
  {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
  (Λ : ∀ j, LatticeRep D c d (size j))

/-- The direct sum of the actions on the symbols. -/
def sumAction :
    Free I k →ₐ[k] PowerSeries (Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) k) :=
  FreeAlgebra.lift k fun x => PowerSeries.mk fun m =>
    Matrix.blockDiagonal' fun j => PowerSeries.coeff m ((Λ j).action (FreeAlgebra.ι k x))

/-- A matrix on two neighbouring positions of a tensor power. -/
def positionMatrix {R ι : Type*} [CommRing R] [DecidableEq ι] {n : ℕ} (B : Matrix (ι × ι) (ι × ι) R)
    (i : Fin (n - 1)) : Matrix (Fin n → ι) (Fin n → ι) R :=
  Matrix.of fun x' x =>
    if ∀ p, p ≠ BraidGroup.left i → p ≠ BraidGroup.right i → x' p = x p then
      B (x' (BraidGroup.left i), x' (BraidGroup.right i))
        (x (BraidGroup.left i), x (BraidGroup.right i))
    else 0

/-- The matrix of `K_2ρ` on the colours `f` of the positions, zero on all other colours. -/
def colourPivot {n : ℕ} (f : Fin n → J) :
    Matrix (Fin n → Σ j, Fin (size j)) (Fin n → Σ j, Fin (size j)) (PowerSeries k) :=
  Matrix.diagonal fun x => if ∀ p, (x p).1 = f p then
    ∏ p, ((QuantumGroup.formalExp (algebraMap ℚ k (1 / 2) * c) ^
      D.weightPairing ((Λ (x p).1).weight (x p).2) D.twoRho : (PowerSeries k)ˣ) : PowerSeries k)
  else 0

variable [Fintype I] [DecidableEq I] {w : List I}

/-- The flip after the R-matrix series on the square of the sum. -/
def braidingMatrix (h : IsStandardData D d w) :
    Matrix ((Σ j, Fin (size j)) × Σ j, Fin (size j)) ((Σ j, Fin (size j)) × Σ j, Fin (size j))
      (PowerSeries k) :=
  Matrix.of fun p' p => matrixEntry ![p'.2, p'.1] ![p.1, p.2]
    (HAdic.extend (kroneckerRep (fun _ : Unit => sumAction Λ) fun _ : Fin 2 => ())
      (rMatrixSeries D d w h))

/-- The matrix of a letter: the braiding at its two positions, or its inverse. -/
def letterBraiding (h : IsStandardData D d w) {n : ℕ} (a : Fin (n - 1) × Bool) :
    Matrix (Fin n → Σ j, Fin (size j)) (Fin n → Σ j, Fin (size j)) (PowerSeries k) :=
  if a.2 then positionMatrix (braidingMatrix Λ h) a.1
  else (positionMatrix (braidingMatrix Λ h) a.1)⁻¹

/-- The trace of a braid word with the colours `f` of the positions at the top against `K_2ρ`. -/
def colouredTrace (h : IsStandardData D d w) {n : ℕ} (f : Fin n → J) (u : BraidWord n) :
    PowerSeries k :=
  ((u.map (letterBraiding Λ h)).prod * colourPivot Λ f).trace

end Canon.FormalQuantumGroup

end
