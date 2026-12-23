import Canon.Other.Proofs.Skein.ChekhovFock.Algebra
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.List.Rotate

/-!
# The classical trace in shear coordinates

A closed immersed curve transverse to the edges of an ideal triangulation crosses edges and, in
each face that it enters, turns to the left, to the right, or back. The product of the shear
matrices of the edges and of the signed matrices of the turns is the lift to `SL₂` of the monodromy
of the curve, so that its trace is a Laurent polynomial whose variables are the square roots of the shear
coordinates.
-/

noncomputable section

namespace Canon

namespace TriangleGluing

/-- The three ways in which a curve leaves a face that it has entered: by the side on the left, by
the side on the right, or by the side of entry. -/
inductive Turn
  | left
  | right
  | back
  deriving DecidableEq

/-- The side of exit of a face entered through side `n`, sides being numbered anticlockwise. -/
def Turn.exitSide (n : Fin 3) : Turn → Fin 3
  | .left => n + 2
  | .right => n + 1
  | _ => n

/-- A passage of a curve through a face: the side through which the face is entered, the turn, and
a sign, that of the number of full turns of the tangent within the face. -/
structure Step (F : Type*) where
  /-- The face and its side of entry. -/
  entry : F × Fin 3
  /-- The turn made in the face. -/
  turn : Turn
  /-- The sign `(-1)^t`, for `t` full turns of the tangent. -/
  sign : ℤˣ

/-- The face and the side through which a passage leaves. -/
def Step.exit {F : Type*} (p : Step F) : F × Fin 3 :=
  (p.entry.1, p.turn.exitSide p.entry.2)

variable {E F : Type*}

/-- The combinatorics of a closed immersed curve that meets the edges, transversally: a non-empty
cyclic list of passages through faces, each of which leaves by a side that is glued to the side of
entry of the next. So a boundary edge is never crossed, and each edge crossed leads from one of
its two sides to the other.


-/
structure CrossingWord (G : TriangleGluing E F) where
  /-- The passages, in the order of the curve. -/
  steps : List (Step F)
  steps_ne_nil : steps ≠ []
  glued : ∀ p ∈ steps.zip (steps.rotate 1),
    G.side p.1.exit.1 p.1.exit.2 = G.side p.2.entry.1 p.2.entry.2 ∧ p.2.entry ≠ p.1.exit

end TriangleGluing

/-- The matrix of a turn inside a face without full turns of the tangent: upper unitriangular for
a turn to the left (`true`) and lower unitriangular for a turn to the right (`false`).


-/
def turnMatrix (A : Type*) [Zero A] [One A] : Bool → Matrix (Fin 2) (Fin 2) A
  | true => !![1, 1; 0, 1]
  | false => !![1, 0; 1, 1]

namespace TriangleGluing

/-- The matrix of a passage through a face with sign `ε = (-1)^t`: `ε` times the matrix of the turn
to the left or to the right, and `ε` times the rotation `!![0, 1; -1, 0]` for a U-turn.


-/
def passageMatrix (A : Type*) [Ring A] : Turn → ℤˣ → Matrix (Fin 2) (Fin 2) A
  | .left, ε => (ε : ℤ) • turnMatrix A true
  | .right, ε => (ε : ℤ) • turnMatrix A false
  | _, ε => (ε : ℤ) • !![0, 1; -1, 0]

variable {E F : Type*} [Fintype E] [DecidableEq E] (R : Type*) [CommRing R]

/-- The matrix `diag(Z_e, Z_e⁻¹)` of the crossing of an edge `e`, `Z_e` standing for the square
root of the shear coordinate of `e`.


-/
def shearMatrix (G : TriangleGluing E F) (e : E) :
    Matrix (Fin 2) (Fin 2) (G.ChekhovFockAlgebra (1 : Rˣ)) :=
  Matrix.diagonal
    ![BasedQuantumTorus.monomial (1 : Rˣ) G.skewAdjacency (Pi.single e 1),
      BasedQuantumTorus.monomial (1 : Rˣ) G.skewAdjacency (Pi.single e (-1))]

/-- The lift to `SL₂` of the monodromy of a closed immersed curve with a given word: the product
`S(e₁) M₁ S(e₂) M₂ ⋯` over its passages, `e_j` being the edge through which the `j`-th passage
enters its face and `M_j` the signed matrix of its turn.


-/
def monodromyMatrix (G : TriangleGluing E F) (w : G.CrossingWord) :
    Matrix (Fin 2) (Fin 2) (G.ChekhovFockAlgebra (1 : Rˣ)) :=
  (w.steps.map fun p =>
    G.shearMatrix R (G.side p.entry.1 p.entry.2) * passageMatrix _ p.turn p.sign).prod

/-- The classical trace of the word of a closed immersed curve: the trace of its monodromy lifted
to `SL₂`, a Laurent polynomial in the variables `Z_e` obtained by taking the square root of each of the shear coordinates.


-/
def classicalTrace (G : TriangleGluing E F) (w : G.CrossingWord) :
    G.ChekhovFockAlgebra (1 : Rˣ) :=
  (G.monodromyMatrix R w).trace

end TriangleGluing

end Canon

end
