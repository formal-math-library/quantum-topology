/-
The bigon: its stated tangles of parallel arcs, the two geometric bases of its stated skein
algebra and the coproduct.
-/
import Canon.Skein.Stated
import Canon.Skein.Splitting
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Skein.BigonArcs

/-!
# The bigon and its geometric bases

The bigon is the closed disc with two points of its boundary removed.  Here it is the strip
`[0, 1] × ℝ`, whose two boundary edges are the left line `{0} × ℝ` and the right line
`{1} × ℝ`, with the orientation of the plane.  Its stated skein algebra is
`Skein.StatedSkein Skein.Bigon.orientation R r`.

A diagram of `n` parallel arcs consists of the horizontal segments `[0, 1] × {j}`, `j < n`, with
a state at each end and a height order of the ends on each edge.  On the right edge the end of a
higher segment is always higher; on the left edge there are two choices, recorded by a sign.

## Main definitions

* `Skein.Bigon.orientation`: the orientation of the strip.
* `Skein.Bigon.arcs R r η μ`: the element of the stated skein algebra presented by `n` parallel
  arcs, the `j`-th from below with state `η j` on the left and `μ j` on the right, a higher arc
  ending higher on both edges.  It is the class of the stated tangle
  `Skein.Bigon.arcs.tangle 1 η μ`; in `Skein.Bigon.arcs.tangle ε η μ` the left end of the `j`-th
  arc lies at the height `ε j`.
* `Skein.Bigon.positiveBasis R r`: the basis of increasingly stated positively ordered diagrams,
  the classes of the tangles `arcs.tangle (-1) η μ` with `η` decreasing and `μ` increasing in
  `j`.  Their height order is the one given by the orientation of the boundary, and the states
  increase with the height on both edges.
* `Skein.Bigon.canonicalBasis R r`: the canonical basis `B_can` of Costantino and Lê, the set of
  the classes of the diagrams of the positive basis with the height order on the left edge
  reversed: the tangles `arcs.tangle 1 η μ` for which `arcs.tangle (-1) η μ` is a diagram of the
  positive basis.  These are the elements `arcs R r η μ` with `η` decreasing and `μ` increasing
  in `j`.
* `Skein.Bigon.IsCoproduct R r Δ`: the algebra homomorphism `Δ` from the stated skein algebra of
  the bigon to its tensor square is the coproduct, the splitting homomorphism for the cut of the
  bigon along its middle line.  The two halves are identified with the bigon by
  `Skein.Bigon.IsCoproduct.half`.
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The bigon as an oriented surface: the strip `[0, 1] × ℝ` with the product of the orientation
of the segment `[0, 1]`, by increasing parameter, and of the orientation of the line in which `1`
is positive.  Its boundary consists of the left edge `{0} × ℝ` and the right edge `{1} × ℝ`; the
boundary orientation runs downwards on the left edge and upwards on the right edge.

See more: costantino-le-stated-skein p.19
Convention: the bigon, a closed disc without two boundary points, is modelled by the strip `Icc 0 1 × ℝ` with the orientation of the plane; its left and right edges are the lines over `0` and `1`. -/
def orientation : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
  thickenedOrientation (Manifold.Orientation.icc 0 1)

/-- The stated tangle of `n` parallel arcs in the thickened bigon.  The `j`-th arc, `j < n`, runs
over the horizontal segment `[0, 1] × {j}`, with vertical framing; its left end has the state
`η j` and lies at the height `ε j`, its right end has the state `μ j` and lies at the height
`j`, and the height changes linearly in between.  So on the right edge a higher segment ends
higher; on the left edge the same holds for `ε = 1`, and the order is reversed for `ε = -1`,
which is the height order given by the orientation of the boundary.  The arcs are bands of
half-width `1 / 4` at the levels `0, …, n - 1` of the strip, counted upwards. -/
def arcs.tangle (ε : ℤˣ) {n : ℕ} (η μ : Fin n → ℤˣ) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0)
      (band (fun j : Fin n => ((ε : ℤ) : ℝ) * ((j : ℕ) : ℝ)) fun j => ((j : ℕ) : ℝ)),
    bandEnds (band (fun j : Fin n => ((ε : ℤ) : ℝ) * ((j : ℕ) : ℝ)) fun j => ((j : ℕ) : ℝ))
      fun j e => bif e then μ j else η j),
    ⟨0, n, fun i => i.elim0, _, fun j e => bif e then μ j else η j,
      isTangleParam_band (fun _ _ h => one_le_abs_units_mul_sub ε h)
        (fun _ _ h => one_le_abs_sub h) _, rfl, rfl⟩⟩

/-- The element `α_{η, μ}` of the stated skein algebra of the bigon presented by `n` parallel
arcs: the class of the stated tangle of the `n` horizontal arcs in which a higher arc ends
higher on both edges, the `j`-th arc from below with the state `η j` on the left edge and the
state `μ j` on the right edge.  So `η` lists the states on the left edge and `μ` the states on
the right edge, both in increasing order of the heights.  For `n = 1` it is the single arc with
the state `η 0` on the left and `μ 0` on the right; with no arc it is the unit.

See more: costantino-le-stated-skein p.19
Convention: the arcs are the horizontal segments at the levels `0, …, n - 1` of the strip, counted upwards, each ending at the height of its level on both edges; `R` is any commutative ring and the unit `r` is the square root of `q`. -/
def arcs (R : Type*) [CommRing R] (r : Rˣ) {n : ℕ} (η μ : Fin n → ℤˣ) :
    StatedSkein orientation R r :=
  StatedSkein.mk orientation R r (arcs.tangle 1 η μ)

/-- The increasingly stated, positively ordered diagrams of parallel arcs: the tangles
`arcs.tangle (-1) η μ`, in which the left end of the arc at the level `j` lies at the height
`-j`, with the states `η` on the left edge decreasing and the states `μ` on the right edge
increasing with the level, for the order of the signs in which `-1` is less than `1`.  So a
higher arc ends higher on the right edge and lower on the left edge, and the states increase
with the height on both edges. -/
def positiveBasis.diagrams :
    Set (StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ) :=
  {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ T = arcs.tangle (-1) η μ}

/-- The basis `B(B; o₊)` of the stated skein algebra of the bigon, as a set of elements: the
classes of the increasingly stated, positively ordered diagrams of `n ≥ 0` parallel arcs.  The
height order on each edge is the one given by the orientation of the boundary, which runs down
the left edge and up the right edge: a higher arc ends higher on the right edge and lower on the
left edge.  The states increase with the height on both edges: with the level of the arc they
increase on the right edge and decrease on the left edge.

See more: costantino-le-stated-skein p.28
Convention: the sequences of states are indexed by the level of the arc, from the bottom, so the states on the left edge, where the height decreases with the level, form a decreasing sequence; the sign `-1` is the state `-` and is less than `1`. -/
def positiveBasis (R : Type*) [CommRing R] (r : Rˣ) : Set (StatedSkein orientation R r) :=
  StatedSkein.mk orientation R r '' positiveBasis.diagrams

/-- The diagrams of the canonical basis.  For `n ≥ 0` and two sequences `η`, `μ` of `n` states,
`arcs.tangle (-1) η μ` and `arcs.tangle 1 η μ` consist of the same `n` arcs, over the same
levels, with the same state at every end and the same heights on the right edge; the left end
of the arc at the level `j` has the height `-j` in the first tangle and the height `j` in the
second one.  So the second tangle is the first one with the height order on the left edge
reversed and everything else kept.  A diagram of the canonical basis is a tangle
`arcs.tangle 1 η μ` whose companion `arcs.tangle (-1) η μ` is one of the increasingly stated,
positively ordered diagrams `positiveBasis.diagrams`. -/
def canonicalBasis.diagrams :
    Set (StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ) :=
  {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ),
    arcs.tangle (-1) η μ ∈ positiveBasis.diagrams ∧ T = arcs.tangle 1 η μ}

/-- The canonical basis `B_can` of the stated skein algebra of the bigon, as a set of elements.
Write `β_{η, μ}` for an increasingly stated diagram of `n ≥ 0` parallel arcs whose ends are
ordered in height, on each edge, by the orientation of the boundary; the classes of these
diagrams form the basis `positiveBasis R r`.  Let `β'_{η, μ}` be the same diagram with the
height order of the ends on the left edge reversed, every end keeping its place and its state
and the right edge keeping its order.  The canonical basis is the set of the classes of the
diagrams `β'_{η, μ}`, one for each diagram `β_{η, μ}` of the positive basis.  After the reversal
a higher arc ends higher on both edges, so `β'_{η, μ}` is a diagram of the element
`arcs R r η μ`, and its states, read upwards, decrease on the left edge and increase on the
right edge.

See more: costantino-le-stated-skein p.28
See more: costantino-le-stated-skein p.27
See more: costantino-le-stated-skein p.28
Convention: the bigon is the strip of `Skein.Bigon.orientation`; the states `+`, `-` are the units `1`, `-1` of `ℤ`, with `-1 < 1`; the sequences of states are indexed by the level of the arc, from the bottom; the unit `r` is a square root of `q`. -/
def canonicalBasis (R : Type*) [CommRing R] (r : Rˣ) : Set (StatedSkein orientation R r) :=
  StatedSkein.mk orientation R r '' canonicalBasis.diagrams

/-- The two halves of the bigon: `IsCoproduct.half 0` embeds the strip as its left half
`[0, 1/2] × ℝ` and `IsCoproduct.half 1` as its right half `[1/2, 1] × ℝ`, by
`(x, y) ↦ ((x + i) / 2, y)`.  Cutting the bigon along the middle line `{1/2} × ℝ` gives two
bigons, which these maps identify with the bigon itself. -/
def IsCoproduct.half (i : Fin 2) (p : Icc (0 : ℝ) 1 × ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one (((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2), p.2)

/-- The coproduct of the stated skein algebra of the bigon, as a property of an algebra
homomorphism `Δ` from this algebra to its tensor square: `Δ` is the splitting homomorphism for
the cut of the bigon along its middle line `{1/2} × ℝ`, the ideal arc that joins its two ideal
points.  The cut gives two bigons, the left half and the right half, which the maps
`IsCoproduct.half 0` and `IsCoproduct.half 1` identify with the bigon itself; the two tensor
factors are the algebras of the left half and of the right half, in this order.  So `Δ` sends
the class of a stated tangle that is vertically transverse to the middle line to the sum, over
the states at the points where the tangle meets the middle line, of the tensor products of the
classes of its two halves with these states on the cut.  The sum is a `finsum` over all pairs
of stated tangles of the bigon that are lifts of the tangle to the two halves; it is zero if
infinitely many lifts have a non-zero term.

See more: costantino-le-stated-skein p.4
See more: costantino-le-stated-skein p.20
Convention: the ideal arc of the cut is the middle line of the strip, the left half is the first tensor factor, and the tensor square is the tensor product indexed by `Fin 2`; the sum over the lifts is a `finsum` over all pairs of stated tangles, zero if infinitely many lifts have a non-zero term. -/
def IsCoproduct (R : Type*) [CommRing R] (r : Rˣ)
    (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r) : Prop :=
  IsTriangularDecomposition.StateSum IsCoproduct.half Δ

end Bigon

end Skein
