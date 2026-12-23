import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Row-by-row evaluation of beaded diagrams

A diagram of a framed link, or of a piece of one, drawn in row form is a list of rows, read from
the top: each row holds one crossing, maximum, minimum or bead, and vertical strands on both
sides of it. Given a module `W` over a commutative ring `k`, two endomorphisms of `W ⊗ W` for the
two kinds of crossing, an element of `W ⊗ W` for a maximum, a linear form on `W ⊗ W` for a
minimum and an endomorphism of `W` for every bead label, each row becomes a linear map between
tensor powers of `W`, and the diagram becomes their composite.

## Main definitions

* `BeadedDiagram.Piece`: what a row may hold.
* `BeadedDiagram.rowMap`: the map `id ⊗ φ ⊗ id` of one row.
* `BeadedDiagram.rowEvaluation`: the composite of the maps of the rows, from the tensor power of
  the number of top end points to that of the number of bottom end points.
-/

noncomputable section

open TensorProduct

namespace BeadedDiagram

/-- The pieces that a row of a beaded diagram may hold: a crossing, of one of two kinds; an
extremum, a maximum or a minimum; or a bead, with its label in `B`. -/
abbrev Piece (B : Type*) : Type _ := Bool ⊕ Bool ⊕ B

namespace Piece

variable {B : Type*}

/-- A crossing of two neighbouring strands. It is `crossing true` when the strand that runs from
the upper left to the lower right passes over the other one, and `crossing false` when it passes
under. -/
@[match_pattern]
abbrev crossing (over : Bool) : Piece B := Sum.inl over

/-- A maximum: an arc with both feet on the lower side of its row. -/
@[match_pattern]
abbrev max : Piece B := Sum.inr (Sum.inl true)

/-- A minimum: an arc that closes off two neighbouring strands of the upper side of its row. -/
@[match_pattern]
abbrev min : Piece B := Sum.inr (Sum.inl false)

/-- A bead with label `b`, sitting on one strand. -/
@[match_pattern]
abbrev bead (b : B) : Piece B := Sum.inr (Sum.inr b)

/-- The number of strands that enter a piece from above. -/
def numAbove : Piece B → ℕ
  | crossing _ => 2
  | max => 0
  | min => 2
  | bead _ => 1

/-- The number of strands that leave a piece below. -/
def numBelow : Piece B → ℕ
  | crossing _ => 2
  | max => 2
  | min => 0
  | bead _ => 1

end Piece

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W] {B : Type*}

variable (k W) in
/-- The first tensor power of `W` is `W`. -/
def powerOneEquiv : ⨂[k]^1 W ≃ₗ[k] W :=
  PiTensorProduct.subsingletonEquiv 0

variable (k W) in
/-- The second tensor power of `W` is `W ⊗ W`. -/
def powerTwoEquiv : ⨂[k]^2 W ≃ₗ[k] W ⊗[k] W :=
  (TensorPower.mulEquiv (n := 1) (m := 1)).symm ≪≫ₗ
    TensorProduct.congr (powerOneEquiv k W) (powerOneEquiv k W)

variable (Xp Xm : Module.End k (W ⊗[k] W)) (c : W ⊗[k] W) (e : W ⊗[k] W →ₗ[k] k)
  (β : B → Module.End k W)

/-- The linear map that a piece stands for, between the tensor powers of `W` given by its
numbers of strands above and below: `Xp` or `Xm` for a crossing, according as its upper left
strand passes over or under; `1 ↦ c` for a maximum, on `W^{⊗0} = k`; `e` for a minimum; `β b`
for a bead with label `b`. -/
def pieceMap : (p : Piece B) → ⨂[k]^p.numAbove W →ₗ[k] ⨂[k]^p.numBelow W
  | .crossing true => (powerTwoEquiv k W).symm.toLinearMap ∘ₗ Xp ∘ₗ (powerTwoEquiv k W).toLinearMap
  | .crossing false => (powerTwoEquiv k W).symm.toLinearMap ∘ₗ Xm ∘ₗ (powerTwoEquiv k W).toLinearMap
  | .max => (TensorPower.algebraMap₀.symm.toLinearMap).smulRight ((powerTwoEquiv k W).symm c)
  | .min => TensorPower.algebraMap₀.toLinearMap ∘ₗ e ∘ₗ (powerTwoEquiv k W).toLinearMap
  | .bead b => (powerOneEquiv k W).symm.toLinearMap ∘ₗ β b ∘ₗ (powerOneEquiv k W).toLinearMap

/-- The linear map of a row that holds the piece `p` with `l` vertical strands on its left and
`r` on its right: `id^{⊗l} ⊗ φ ⊗ id^{⊗r}`, where `φ` is the map of `p`. -/
def rowMap (l : ℕ) (p : Piece B) (r : ℕ) :
    ⨂[k]^(l + (p.numAbove + r)) W →ₗ[k] ⨂[k]^(l + (p.numBelow + r)) W :=
  TensorPower.mulEquiv.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id
      (TensorPower.mulEquiv.toLinearMap ∘ₗ
        TensorProduct.map (pieceMap Xp Xm c e β p) LinearMap.id ∘ₗ
        TensorPower.mulEquiv.symm.toLinearMap) ∘ₗ
    TensorPower.mulEquiv.symm.toLinearMap

/-- The *row-by-row evaluation* of a beaded diagram in row form. The evaluation data are a module
`W` over a commutative ring `k`, endomorphisms `Xp` and `Xm` of `W ⊗ W` for the two kinds of
crossing, an element `c` of `W ⊗ W` for a maximum, a linear form `e` on `W ⊗ W` for a minimum,
and an endomorphism `β b` of `W` for every bead label `b`. The diagram is the list `D` of its
rows, from the top: the row `(l, p)` holds the piece `p` at position `l + 1`, with `l` vertical
strands on its left and all the remaining strands on its right. For a diagram with `a` end
points on top and `d` at the bottom the evaluation is the composite
`f_N ∘ ⋯ ∘ f_1 : W^{⊗a} → W^{⊗d}` of the maps `f_j = id^{⊗l} ⊗ φ ⊗ id^{⊗r}` of its rows, the
top row acting first. For a closed diagram, `a = d = 0`, it is an endomorphism of `W^{⊗0} = k`,
that is the scalar `(f_N ∘ ⋯ ∘ f_1)(1)`.

See more: standard textbooks
Convention: the evaluation is `0` if some row does not fit the strands that reach it or the last row does not leave `d` strands; a row `(l, p)` holds `p` at the source's position `i = l + 1`; for `a = d = 0` the source's value in `k` is the image of `1`, read through `TensorPower.algebraMap₀`. -/
def rowEvaluation : List (ℕ × Piece B) → (a d : ℕ) → ⨂[k]^a W →ₗ[k] ⨂[k]^d W
  | [], a, d => if h : a = d then (TensorPower.cast k W h).toLinearMap else 0
  | (l, p) :: D, a, d =>
    if h : l + p.numAbove ≤ a then
      rowEvaluation D (l + (p.numBelow + (a - (l + p.numAbove)))) d ∘ₗ
        rowMap Xp Xm c e β l p (a - (l + p.numAbove)) ∘ₗ
        (TensorPower.cast k W
          (show a = l + (p.numAbove + (a - (l + p.numAbove))) by omega)).toLinearMap
    else 0

end BeadedDiagram
