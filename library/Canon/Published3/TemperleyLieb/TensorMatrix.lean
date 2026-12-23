/-
The matrices by which Temperley–Lieb diagrams act on the tensor powers of a free module with a
nondegenerate bilinear form.
-/
import Canon.TemperleyLieb.Diagram
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Temperley–Lieb diagrams on tensor powers

Let `V` be a free module with a finite basis `ι` and a nondegenerate bilinear form, which has the
matrix `E`. The vectors of `V^⊗n` are written in coordinates on words: the word `s : Fin n → ι`
stands for the basis vector `s 0 ⊗ ⋯ ⊗ s (n - 1)`. A crossingless diagram acts from the tensor
power of its bottom points to that of its top points.

* `Published3.TemperleyLieb.tensorMatrix`: the matrix of the action.
* `Published3.TemperleyLieb.loopValue`: the value of a circle.
* `Published3.TemperleyLieb.quantumForm`: the form of the natural module of quantum `sl₂`.
-/

namespace Published3.TemperleyLieb

open TemperleyLiebB

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (E : GL ι R)

/-- The contribution of the boundary point `x` of a diagram, for the letters `s` on the bottom and
`t` on the top, when the arc of `x` ends at `y`. An arc between two points of one edge contributes
at its left end only: the form of its two letters on the bottom, the entry of the inverse matrix on
the top. An arc between the two edges contributes `1` if its ends carry the same letter, and `0` if
they do not. -/
def arcFactor {m n : ℕ} (s : Fin m → ι) (t : Fin n → ι) : Fin m ⊕ Fin n → Fin m ⊕ Fin n → R
  | Sum.inl i, Sum.inl j => if i < j then E (s i) (s j) else 1
  | Sum.inl i, Sum.inr j => if s i = t j then 1 else 0
  | Sum.inr j, Sum.inl i => if s i = t j then 1 else 0
  | Sum.inr i, Sum.inr j => if i < j then E⁻¹ (t i) (t j) else 1

/-- The matrix of the map `V^⊗m → V^⊗n` given by a crossingless diagram `d` with `m` points on the
bottom and `n` points on the top, for a free module `V` with the basis `ι` and the bilinear form
`E`. Columns and rows are numbered by words of `m` and of `n` basis vectors. Read upwards, an arc
between two bottom points evaluates the form at the two tensor factors, an arc between two top
points creates the tensor dual to the form, with the coefficients `E⁻¹ x y` at `x ⊗ y`, and the
arcs from the bottom to the top carry the remaining factors over in their order.

See more: bpw-quantum-link-homology p.69
See more: costantino-le-stated-skein p.48
Convention: the basis and the nondegenerate form are arbitrary, over any commutative ring. Both sources have two basis vectors; the form of the first is `quantumForm q`, and that of the second is a multiple of `quantumForm (-q ^ 2)`. -/
def tensorMatrix {m n : ℕ} (d : Diagram m n) : Matrix (Fin n → ι) (Fin m → ι) R :=
  fun t s => ∏ x, arcFactor E s t x (d.1 x)

/-- The value of a circle, an arc on the top closed by an arc on the bottom: the form evaluated at
its dual tensor. -/
def loopValue : R :=
  ∑ x, ∑ y, E x y * E⁻¹ x y

/-- The evaluation form of the natural module of quantum `sl₂` at the unit `q`, on the basis `v₊`,
`v₋`, here the letters `0` and `1`: it is `q` at `v₊ ⊗ v₋`, `1` at `v₋ ⊗ v₊`, and `0` at the two
other basis vectors. The dual tensor, read off from the inverse matrix, is
`v₊ ⊗ v₋ + q⁻¹ v₋ ⊗ v₊`.

See more: bpw-quantum-link-homology p.69 -/
def quantumForm (q : Rˣ) : GL (Fin 2) R where
  val := !![0, (q : R); 1, 0]
  inv := !![0, 1; ((q⁻¹ : Rˣ) : R), 0]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

end Published3.TemperleyLieb
