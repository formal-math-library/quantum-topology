/-
The numbered matrices and crossing relations of the generalised Alexander polynomial.
-/
import Canon.Virtual.GeneralizedAlexander

/-!
# The generalised Alexander polynomial from a numbering of the crossings

A numbering of the classical crossings of an oriented virtual link diagram puts its short arcs in
the order `a₁, …, a₂ₙ`.  In that order the generalised Alexander polynomial is the determinant of
a block diagonal matrix minus a permutation matrix, and it is compared with the determinant of
the linear relations of the crossings.

The relations are those of the Alexander module of the extended group of Silver and Williams,
written with `s` and `t`; they are those of the block matrix at `s⁻¹`, `t⁻¹` up to invertible row
operations.  The index `(i, 0)` stands for the short arc number `2i - 1` and `(i, 1)` for number
`2i`.

## Main definitions

* `StandardForms.VirtualAlexander.Numbering`: a numbering of the classical crossings.
* `StandardForms.VirtualAlexander.shortArc`: the short arc with a given number.
* `StandardForms.VirtualAlexander.crossingBlocks`: the block diagonal matrix `M_D`.
* `StandardForms.VirtualAlexander.successorMatrix`: the permutation matrix `P_D`.
* `StandardForms.VirtualAlexander.crossingRelations`: the coefficients of the crossing relations of
  a linear switch.
* `StandardForms.VirtualAlexander.relationDeterminant`: their determinant, `G_D` for the switch of
  the Alexander biquandle.
* `StandardForms.VirtualAlexander.numPositive`, `StandardForms.VirtualAlexander.numNegative`:
  the numbers `n₊` and `n₋` of positive and negative crossings.
-/

namespace StandardForms.VirtualAlexander

open Virtual Virtual.OrientedDiagram

/-- A numbering `1, …, n` of the classical crossings of an oriented virtual link diagram: a
bijection with `Fin n`.

See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: virtual crossings get no number, and crossing number i is the image of i - 1. -/
abbrev Numbering (X : OrientedDiagram) (n : ℕ) : Type := Fin n ≃ X.ClassicalCrossing

variable (X : OrientedDiagram) {n : ℕ} (ν : Numbering X n) {R : Type*} [CommRing R]

/-- Whether the crossing with number `i` is positive. -/
def IsPositiveAt (i : Fin n) : Prop :=
  X.code.sign X.orientation (ν i) = 1

instance (i : Fin n) : Decidable (IsPositiveAt X ν i) := by
  unfold IsPositiveAt; infer_instance

/-- The short arc `a₂ᵢ₋₁` (second index `0`) or `a₂ᵢ` (second index `1`) that arrives at the
crossing with number `i`, given as the passage that it enters: under then over at a positive
crossing, over then under at a negative one.

See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: the pair arriving at a crossing is (under, over) at a positive and (over, under) at a negative one, matching the printed blocks; index (i, 0) is number 2i - 1 and (i, 1) is number 2i. -/
def shortArc (j : Fin n × Fin 2) : X.Passage :=
  (ν j.1, if IsPositiveAt X ν j.1 then j.2 == 1 else j.2 == 0)

/-- The block diagonal matrix `M_D`: at crossing number `i` the block
`(1/t, 1 - 1/(st); 0, 1/s)` if the crossing is positive and `(s, 0; 1 - st, t)` if it is negative.

See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: the entries are taken at any two units s, t of a commutative ring. -/
def crossingBlocks (s t : Rˣ) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) R := fun j k =>
  if j.1 = k.1 then
    (if IsPositiveAt X ν j.1 then
      !![((t⁻¹ : Rˣ) : R), 1 - (((s * t)⁻¹ : Rˣ) : R); 0, ((s⁻¹ : Rˣ) : R)]
    else !![(s : R), 0; 1 - (s : R) * t, (t : R)]) j.2 k.2
  else 0

/-- The permutation matrix `P_D`: the entry at `(j, k)` is `1` when the short arc number `k`
follows number `j` along its component, virtual crossings being ignored, and `0` otherwise.

See more: boden-chrisman-virtual-concordance-generalized p.5
Convention: the row is that of the earlier short arc and the column that of the one directly after it. -/
def successorMatrix : Matrix (Fin n × Fin 2) (Fin n × Fin 2) R := fun j k =>
  if X.JoinedTo (shortArc X ν j) (shortArc X ν k) then 1 else 0

/-- The coefficient, at the short arc number `k`, of the short arc that arrives at the crossing
number `i` over if `o` is true and under otherwise. -/
def incoming (i : Fin n) (o : Bool) (k : Fin n × Fin 2) : R :=
  if shortArc X ν k = (ν i, o) then 1 else 0

/-- The coefficient, at the short arc number `k`, of the short arc that leaves the crossing
number `i` over if `o` is true and under otherwise. -/
def outgoing (i : Fin n) (o : Bool) (k : Fin n × Fin 2) : R :=
  if X.JoinedTo (ν i, o) (shortArc X ν k) then 1 else 0

/-- The coefficient matrix of the linear equations for colouring the short arcs by a linear
biquandle with switch `S`, acting on pairs (under, over): a column for each numbered short arc and
two rows for each crossing.  With `a`, `b` arriving under and over and `a'`, `b'` leaving under and
over, the equations are `(a', b') = S (a, b)` at a positive crossing and `(a, b) = S (a', b')` at
a negative one.  For the switch `(t, 1 - st; 0, s)` of the Alexander biquandle they are
`b' = s b` and `a' = t a + (1 - st) b`, and the same with arriving and leaving arcs exchanged.

See more: standard textbooks
Convention: the equation of the over strand is the first row; S is any matrix, its braid equation mattering for invariance only; S takes arriving to leaving arcs at a positive crossing and leaving to arriving ones at a negative crossing. -/
def crossingRelations (S : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin n × Fin 2) (Fin n × Fin 2) R :=
  fun r k =>
    if IsPositiveAt X ν r.1 then
      if r.2 = 0 then
        outgoing X ν r.1 true k - S 1 0 * incoming X ν r.1 false k -
          S 1 1 * incoming X ν r.1 true k
      else
        outgoing X ν r.1 false k - S 0 0 * incoming X ν r.1 false k -
          S 0 1 * incoming X ν r.1 true k
    else
      if r.2 = 0 then
        incoming X ν r.1 true k - S 1 0 * outgoing X ν r.1 false k -
          S 1 1 * outgoing X ν r.1 true k
      else
        incoming X ν r.1 false k - S 0 0 * outgoing X ν r.1 false k -
          S 0 1 * outgoing X ν r.1 true k

/-- The determinant of the linear equations for colouring by a linear biquandle with switch `S`,
and `0` when some component meets no classical crossing, as that short arc is in no equation.  For
the switch `(t, 1 - st; 0, s)` of the Alexander biquandle it is the determinant `G_D(s, t)`.

See more: standard textbooks
Convention: S is any matrix on pairs (under, over), from arriving to leaving arcs at a positive crossing; 0 when some component meets no classical crossing, and 1 for the diagram without curves. -/
def relationDeterminant (S : Matrix (Fin 2) (Fin 2) R) : R :=
  if X.numCrossingFreeComponents = 0 then (crossingRelations X ν S).det else 0

/-- The number `n₊` of positive classical crossings of an oriented virtual link diagram.

See more: standard textbooks
Convention: positive by the right-handed rule of `Diagram.PD.sign`; virtual crossings are not counted. -/
def numPositive : ℕ :=
  (Finset.univ.filter fun c : X.ClassicalCrossing => X.code.sign X.orientation c = 1).card

/-- The number `n₋` of negative classical crossings of an oriented virtual link diagram.

See more: standard textbooks
Convention: negative by the right-handed rule of `Diagram.PD.sign`; virtual crossings are not counted. -/
def numNegative : ℕ :=
  (Finset.univ.filter fun c : X.ClassicalCrossing => X.code.sign X.orientation c = -1).card

end StandardForms.VirtualAlexander
