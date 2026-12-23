import Canon.Topology.ThreeManifold.HeegaardFloer.PointedDiagram
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finsupp.Defs

namespace PointedHeegaardDiagram

variable (D : PointedHeegaardDiagram)

/-- A generator of the chain complex of a pointed Heegaard diagram: a formal sum of `g + k − 1`
distinct points, read as a finite set of points of α ∩ β, such that each α circle and each β
circle contains one of them. The points are taken in α ∩ β: since each of the `g + k − 1`
disjoint α circles holds one of `g + k − 1` points, every point lies on an α circle, and likewise
on a β circle. The basepoints are not used. With `k ≥ 1` the subtraction `g + k − 1` is honest.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def IsGenerator (x : Finset D.Point) : Prop :=
  x.card = D.g + D.k - 1 ∧ (∀ i, ∃ p ∈ x, D.alphaOf p = i) ∧ ∀ j, ∃ p ∈ x, D.betaOf p = j

/-- The point chain `∂(∂(φ)|_α)` of a 2-chain `φ` (a formal sum of regions with integer
coefficients, `φ : D.Region →₀ ℤ`), read at a crossing `p`: each α arc with
ends carries the coefficient `φ(left) − φ(right)` in `∂φ` (the boundary of a region runs with the
region on its left), and its boundary is head − tail. A point-free α circle contributes nothing.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def alphaBoundaryChain [DecidableEq D.Point] (φ : D.Region →₀ ℤ) (p : D.Point) : ℤ :=
  ∑ a, (D.alphaEnds a).elim 0 (fun e => (φ (D.alphaLeft a) - φ (D.alphaRight a)) *
    ((if e.2 = p then 1 else 0) - (if e.1 = p then 1 else 0)))

/-- `π_2(x, y)`: the 2-chains `φ` with `∂(∂(φ)|_α) = y − x`, the sets `x`, `y` read as sums of
their points. The print defines it for two generators; the generator clauses are carried by the
statements that use it (here: `IsEmptyEmbeddedGon`).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def piTwo [DecidableEq D.Point] (x y : Finset D.Point) : Set (D.Region →₀ ℤ) :=
  {φ | ∀ p, D.alphaBoundaryChain φ p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0)}

/-- `π^0_2(x, y)`: the domains `φ ∈ π_2(x, y)` with `n_{w_i}(φ) = 0` for every basepoint, where
`n_{w_i}(φ)` is the coefficient of the region containing `w_i`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 3.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def piTwoZero [DecidableEq D.Point] (x y : Finset D.Point) : Set (D.Region →₀ ℤ) :=
  {φ | φ ∈ D.piTwo x y ∧ ∀ i, φ (D.basepoint i) = 0}

/-- The point measure `µ_p(φ)` at a crossing `p`: the average of the coefficients of `φ` at the
four regions around `p`. The four quadrants are counted with multiplicity, since a region may
recur at a crossing. The source states it at the coordinates of a generator; here it is
defined at every crossing.
The diagram records each crossing as a transverse cross with four corner regions. So no
tangency occurs, and the four regions around a crossing are always defined.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2, pdf p. 4.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def pointMeasure (φ : D.Region →₀ ℤ) (p : D.Point) : ℚ :=
  (∑ s : Bool, ∑ t : Bool, (φ (D.corner p s t) : ℚ)) / 4

/-- The turn between two darts (arcs with a direction, `true` = along the arc) with the region
`R` on their left: the first arrives at a crossing `p`, the second, of the other family, leaves
`p` in the direction that the sign of `p` fixes; the relation of the field `euler_eq`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2 (the region), pdf p. 3.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def boundaryTurn (R : D.Region) (d d' : {d : (D.AlphaArc ⊕ D.BetaArc) × Bool // d.1.elim
      (fun a => cond d.2 (D.alphaLeft a) (D.alphaRight a))
      (fun b => cond d.2 (D.betaLeft b) (D.betaRight b)) = R}) : Prop :=
  d.1.1.isLeft ≠ d'.1.1.isLeft ∧ ∃ p q q',
    (d.1.1.elim D.alphaEnds D.betaEnds).map (fun e => cond d.1.2 e e.swap) = some (q, p) ∧
    (d'.1.1.elim D.alphaEnds D.betaEnds).map (fun e => cond d'.1.2 e e.swap) = some (p, q') ∧
    d'.1.2 = (D.positive p == (d.1.1.isLeft == d.1.2))

/-- The boundary cycles of a region `R`: the classes of the darts with `R` on their left under
the turn at the crossings, exactly as counted in the field `euler_eq`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §2.2 (the region), pdf p. 3.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def boundaryCycles (R : D.Region) : Type :=
  Quot (D.boundaryTurn R)

/-- The Euler characteristic of the closure of the union of the regions of coefficient 1 of
`φ`, computed as follows:
* each such region counts `2 −` its number of boundary cycles (its compactly supported Euler
  characteristic);
* each arc with ends in the closure counts `−1`;
* each crossing in the closure counts `+1`;
* a point-free circle counts `0`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §3, Definition 3.2, pdf p. 5.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
noncomputable def supportEuler (φ : D.Region →₀ ℤ) : ℤ :=
  (∑ R ∈ Finset.univ.filter (fun R => φ R = 1), (2 - (Nat.card (D.boundaryCycles R) : ℤ))) -
    ((Nat.card {a // (D.alphaEnds a).isSome ∧ (φ (D.alphaLeft a) = 1 ∨ φ (D.alphaRight a) = 1)}
      : ℤ) +
      Nat.card {b // (D.betaEnds b).isSome ∧ (φ (D.betaLeft b) = 1 ∨ φ (D.betaRight b) = 1)}) +
    Nat.card {p // ∃ s t, φ (D.corner p s t) = 1}

/-- The regions where `φ` takes the value 1 have a union that is an embedded disc, as seen
through the combinatorics: its closure is a surface with boundary (at no crossing do exactly two
opposite quadrants lie in it), it is connected (its regions are joined across arcs with both
sides in it), and its Euler characteristic is 1; in the oriented Σ this is a closed disc.
On a diagram that glues to a surface the first clause follows from the other two (not proved here).
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §3, Definition 3.2, pdf p. 5.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def IsEmbeddedDisc (φ : D.Region →₀ ℤ) : Prop :=
  (∀ p, ¬ ((φ (D.corner p true true) = 1 ↔ φ (D.corner p false false) = 1) ∧
      (φ (D.corner p true false) = 1 ↔ φ (D.corner p false true) = 1) ∧
      (φ (D.corner p true true) = 1 ↔ ¬ φ (D.corner p true false) = 1))) ∧
    (∀ r r', φ r = 1 → φ r' = 1 → Relation.EqvGen (fun u v => φ u = 1 ∧ φ v = 1 ∧
      ((∃ a, D.alphaLeft a = u ∧ D.alphaRight a = v) ∨
        ∃ b, D.betaLeft b = u ∧ D.betaRight b = v)) r r') ∧
    D.supportEuler φ = 1

/-- The vertices of the boundary of the support of a 0/1 chain `φ`: the crossings where one or
three quadrants carry coefficient 1 (`µ = 1/4` or `3/4`), there the boundary turns from an α arc
to a β arc.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §3, Definition 3.2, pdf p. 5.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def vertices (φ : D.Region →₀ ℤ) : Finset D.Point :=
  Finset.univ.filter (fun p => D.pointMeasure φ p = 1 / 4 ∨ D.pointMeasure φ p = 3 / 4)

/-- A crossing in the interior of the closure of the support of `φ`: all four of its quadrants
carry coefficient 1. Arcs inside the disc belong to the interior; the interior is not the union
of the open regions.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §3, Definition 3.2, pdf p. 5.

Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def IsInteriorPoint (φ : D.Region →₀ ℤ) (p : D.Point) : Prop :=
  ∀ s t, φ (D.corner p s t) = 1

/-- An empty embedded 2n-gon: for generators `x`, `y`, a domain `φ ∈ π^0_2(x, y)` with
coefficients 0 and 1 that is topologically an embedded disk (read as `IsEmbeddedDisc`) with `2n`
vertices on its boundary, with `µ_v(φ) = 1/4` at each vertex `v`, and with no coordinate of `x`
or `y` in its interior. The page takes `n` positive; here `n` is any natural number, with the
same clauses at `n = 0` (a disc without corners). Nice and admissible are not hypotheses.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §3, Definition 3.2, pdf p. 5.
Catalogue: qt-def-empty-embedded-polygon-in-a-heegaard-diagram. -/
def IsEmptyEmbeddedGon [DecidableEq D.Point] (n : ℕ) (x y : Finset D.Point)
    (φ : D.Region →₀ ℤ) : Prop :=
  D.IsGenerator x ∧ D.IsGenerator y ∧ φ ∈ D.piTwoZero x y ∧ (∀ R, φ R = 0 ∨ φ R = 1) ∧
    D.IsEmbeddedDisc φ ∧ (D.vertices φ).card = 2 * n ∧
    (∀ v ∈ D.vertices φ, D.pointMeasure φ v = 1 / 4) ∧
    ∀ p, (p ∈ x ∨ p ∈ y) → ¬ D.IsInteriorPoint φ p

/-- An empty embedded bigon: an empty embedded 2n-gon with `n = 1`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §3, after Definition 3.2, pdf p. 5.
Catalogue: qt-def-empty-embedded-bigon-in-a-heegaard-diagram. -/
def IsEmptyEmbeddedBigon [DecidableEq D.Point] (x y : Finset D.Point) (φ : D.Region →₀ ℤ) :
    Prop :=
  D.IsEmptyEmbeddedGon 1 x y φ

/-- An empty embedded square: an empty embedded 2n-gon with `n = 2`.
See more: Sucharit Sarkar and Jiajun Wang, An algorithm for computing some Heegaard Floer
  homologies, §3, after Definition 3.2, pdf p. 5.
Catalogue: qt-def-empty-embedded-square-in-a-heegaard-diagram. -/
def IsEmptyEmbeddedSquare [DecidableEq D.Point] (x y : Finset D.Point) (φ : D.Region →₀ ℤ) :
    Prop :=
  D.IsEmptyEmbeddedGon 2 x y φ

end PointedHeegaardDiagram
