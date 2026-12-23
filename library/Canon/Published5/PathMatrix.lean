import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Matrices between paths

A family `P` of sets gives for every vertex `v` the paths that end in `v`, and edges in a family `E`
prolong them. Matrices between two families of paths act on longer paths, and so do matrices between
the possible last edges.

## Main definitions

* `Published5.Prolong`: the paths that are longer by one edge.
* `Published5.amplify`: matrices that act on the initial part of a path.
* `Published5.whisker`: matrices that act on the last edge.
* `Published5.exchange`: matrices that act on the last two edges.
* `Published5.cellMatrix`: the matrices of a function of cells.
-/

open scoped Kronecker

namespace Published5

variable {V V' W W' X : Type}

/-- The paths of a family `P` followed by an edge of `E` that ends in `w`. -/
abbrev Prolong (P : V → Type) (E : V → W → Type) (w : W) : Type :=
  (v : V) × P v × E v w

/-- A path with two more edges, the two edges taken together. -/
def prolongAssoc {P : V → Type} {E : V → W → Type} {F : W → X → Type} {x : X} :
    Prolong (Prolong P E) F x ≃ Prolong P (fun v => Prolong (E v) F) x where
  toFun p := ⟨p.2.1.1, p.2.1.2.1, p.1, p.2.1.2.2, p.2.2⟩
  invFun p := ⟨p.2.2.1, ⟨p.1, p.2.1, p.2.2.2.1⟩, p.2.2.2.2⟩

/-- The values of a function of cells as matrices. A cell has a top edge from `x` to `y`, a left
edge from `x` to `z`, a right edge from `y` to `w` and a bottom edge from `z` to `w`. For fixed `x`
and `w` the rows of the matrix are the paths through `y`, and its columns are the paths through
`z`. -/
def cellMatrix {top : V → V' → Type} {left : V → W → Type} {right : V' → W' → Type}
    {bottom : W → W' → Type} (val : ∀ {x y z w}, top x y → left x z → right y w → bottom z w → ℂ)
    (x : V) (w : W') : Matrix (Prolong (top x) right w) (Prolong (left x) bottom w) ℂ :=
  Matrix.of fun p q => val p.2.1 q.2.1 p.2.2 q.2.2

variable [DecidableEq V]

/-- Matrices between two families of paths act on the paths with one more edge, which they leave
alone. -/
def amplify {P Q : V → Type} (E : V → W → Type) [∀ v w, DecidableEq (E v w)]
    (x : ∀ v, Matrix (P v) (Q v) ℂ) (w : W) : Matrix (Prolong P E w) (Prolong Q E w) ℂ :=
  Matrix.blockDiagonal' fun v => x v ⊗ₖ (1 : Matrix (E v w) (E v w) ℂ)

/-- Matrices between two families of edges act on the paths that end with such an edge and leave
the rest of the path alone. -/
def whisker (P : V → Type) [∀ v, DecidableEq (P v)] {E F : V → W → Type}
    (c : ∀ v w, Matrix (E v w) (F v w) ℂ) (w : W) :
    Matrix (Prolong P E w) (Prolong P F w) ℂ :=
  Matrix.blockDiagonal' fun v => (1 : Matrix (P v) (P v) ℂ) ⊗ₖ c v w

/-- Matrices between two families of pairs of consecutive edges act on the paths that end with such
a pair. -/
def exchange (P : V → Type) [∀ v, DecidableEq (P v)] {E : V → W → Type} {F : W → X → Type}
    {E' : V → W' → Type} {F' : W' → X → Type}
    (c : ∀ v x, Matrix (Prolong (E v) F x) (Prolong (E' v) F' x) ℂ) (x : X) :
    Matrix (Prolong (Prolong P E) F x) (Prolong (Prolong P E') F' x) ℂ :=
  (whisker P c x).submatrix prolongAssoc prolongAssoc

end Published5
