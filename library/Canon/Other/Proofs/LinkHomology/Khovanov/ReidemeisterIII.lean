import Canon.Other.Proofs.LinkHomology.Khovanov.ReidemeisterI

/-!
# A third Reidemeister move with ordered crossings

For the explicit proof that the third move preserves Khovanov homology the three crossings of the
triangle come last and are named by their positions: in `D` the crossings `a`, `b` lie on the
sliding strand, which is over at both of them or under at both, and the `0`-smoothing of `c` turns
the triangle into a bigon that cuts off a small circle when `a` gets the `0`- and `b` the
`1`-smoothing. Once `c` and `c'` are both `1`-smoothed, `a'` and `b'` lie in the places of `a`
and `b`, so in `D'` the small circle occurs for the opposite choice.
-/

namespace Canon.LinkHomology

/-- Among at least three crossings, one of the last three. -/
def lastThreeCrossing {m : ℕ} (h : 3 ≤ m) (k : Fin 3) : Fin m :=
  ⟨m - 3 + k, Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (Nat.sub_add_cancel h).le⟩

/-- The step from a side of the triangle to the next at their common corner, given the slot `s`
at which the side of the sliding strand starts: anticlockwise if that strand is over there,
clockwise if it is under. -/
def cornerTurn (s : Fin 4) : Fin 4 := if (s : ℕ) % 2 = 1 then 1 else 3

/-- The slot of the slid diagram that a slot of the triangle diagram becomes: the ends move as
the triangle slide says, the corners being read from `c` if the sliding strand is under, and the
crossings of the sliding strand with the other two strands exchange their places in the order. -/
def slidSlot {D D' : UnorientedDiagram} (h : D.numCrossings = D'.numCrossings)
    (h3 : 3 ≤ D.numCrossings) (s t u : Fin 4) (x : Fin D.numCrossings × Fin 4) :
    Fin D'.numCrossings × Fin 4 :=
  let a := lastThreeCrossing h3 0
  let b := lastThreeCrossing h3 1
  let c := lastThreeCrossing h3 2
  let y := if (s : ℕ) % 2 = 1 then D.triangleSlide a b c s t u x
    else D.triangleSlide c b a u (t + 3) s x
  (Fin.cast h (Equiv.swap a b y.1), y.2)

/-- A third Reidemeister move from `D` to `D'` in standard position: the crossings not involved
come first, in one order for both diagrams, and the corners `a`, `b`, `c` of the triangle, last;
the side from `a` to `b` belongs to the sliding strand, which is over at both ends or under at
both, and the `0`-smoothing of `c` makes a bigon of the triangle. Sliding the triangle gives `D'`,
the crossing of `D'` numbered as `a` being the one of the strands that met at `b`, and conversely;
signs are kept.


-/
structure ReidemeisterThreeData (D D' : LinkDiagram) where
  /-- The number of crossings is unchanged. -/
  numCrossings_eq : D.numCrossings = D'.numCrossings
  /-- There are at least the three crossings of the triangle. -/
  three_le : 3 ≤ D.numCrossings
  /-- The number of free circles is unchanged. -/
  numFreeCircles_eq : D.numFreeCircles = D'.numFreeCircles
  /-- The slot of `a` at which the side to `b` starts. -/
  s : Fin 4
  /-- The slot of `b` at which the side from `a` ends. -/
  t : Fin 4
  /-- The slot of `c` at which the side from `b` ends. -/
  u : Fin 4
  /-- The sliding strand is over at both `a` and `b` or under at both. -/
  t_parity : (t : ℕ) % 2 = (s : ℕ) % 2
  /-- The side from `b` is at `c` under if the sliding strand is over and over if it is under, so
  that the `0`-smoothing of `c` closes the corner of the triangle. -/
  u_parity : (u : ℕ) % 2 ≠ (s : ℕ) % 2
  /-- The side from `a` to `b`. -/
  edge_ab : D.edge (lastThreeCrossing three_le 0, s) = (lastThreeCrossing three_le 1, t)
  /-- The side from `b` to `c` starts next to that from `a`. -/
  edge_bc : D.edge (lastThreeCrossing three_le 1, t + cornerTurn s) =
    (lastThreeCrossing three_le 2, u)
  /-- The side from `c` to `a` closes the triangle. -/
  edge_ca : D.edge (lastThreeCrossing three_le 2, u + cornerTurn s) =
    (lastThreeCrossing three_le 0, s - cornerTurn s)
  /-- The slide carries the edges of `D` to those of `D'`. -/
  edge_eq : ∀ x : Fin D.numCrossings × Fin 4,
    slidSlot numCrossings_eq three_le s t u (D.edge x) =
      D'.edge (slidSlot numCrossings_eq three_le s t u x)
  /-- Every crossing keeps its sign. -/
  isPositive_eq : ∀ c : Fin D.numCrossings,
    D'.isPositive (Fin.cast numCrossings_eq
      (Equiv.swap (lastThreeCrossing three_le 0) (lastThreeCrossing three_le 1) c)) =
      D.isPositive c

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

/-- The crossing `a` of `D`, the third from the end.

-/
def crossingA : Fin D.numCrossings := lastThreeCrossing M.three_le 0

/-- The crossing `b` of `D`, the last but one.

-/
def crossingB : Fin D.numCrossings := lastThreeCrossing M.three_le 1

/-- The crossing `c` of `D`, the last.

-/
def crossingC : Fin D.numCrossings := lastThreeCrossing M.three_le 2

/-- The crossing of `D'` in the same place of the order as a crossing of `D`; `a'`, `b'`, `c'`
are the values at `a`, `b`, `c`.

-/
def samePlace (c : Fin D.numCrossings) : Fin D'.numCrossings := Fin.cast M.numCrossings_eq c

/-- The point of `D'` that a point of `D` becomes in the slide. -/
def slidPoint : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram :=
  Sum.elim (fun x => .inl (slidSlot M.numCrossings_eq M.three_le M.s M.t M.u x))
    (fun k => .inr (Fin.cast M.numFreeCircles_eq k))

/-- How points correspond when `D` is resolved as `100` and `D'` as `010` at the last three
crossings: off the sides of the triangle as in the slide, and each side goes with an end of the
arc that it lies on. -/
def bigonPoint : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram :=
  Sum.elim
    (fun x => M.slidPoint (.inl
      (if x ∈ [(M.crossingA, M.s), (M.crossingB, M.t)] then (M.crossingA, M.s + cornerTurn M.s)
      else if x ∈ [(M.crossingB, M.t + cornerTurn M.s), (M.crossingC, M.u),
          (M.crossingC, M.u + cornerTurn M.s), (M.crossingA, M.s - cornerTurn M.s)]
        then (M.crossingA, M.s + 2)
      else x)))
    (fun k => M.slidPoint (.inr k))

/-- How points correspond when `c` and `c'` both have the `1`-smoothing: off the two sides at `c`
as in the slide, and each of these sides goes with an end of the arc that it lies on. -/
def isotopyPoint : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram :=
  Sum.elim
    (fun x => M.slidPoint (.inl
      (if x ∈ [(M.crossingB, M.t + cornerTurn M.s), (M.crossingC, M.u)] then
        (M.crossingC, M.u - cornerTurn M.s)
      else if x ∈ [(M.crossingC, M.u + cornerTurn M.s), (M.crossingA, M.s - cornerTurn M.s)] then
        (M.crossingC, M.u + 2)
      else x)))
    (fun k => M.slidPoint (.inr k))

variable (R : Type*) [CommRing R]

/-- The part of the bracket of `D` in which the last three crossings are resolved as `E` says.

-/
def part (E : Finset (Fin D.numCrossings)) :
    Submodule R (KhovanovGenerator D.toUnorientedDiagram → R) :=
  resolutionPart R D.toUnorientedDiagram {M.crossingA, M.crossingB, M.crossingC} E

/-- The part of the bracket of `D'` in which its last three crossings are resolved as `E` says.

-/
def part' (E : Finset (Fin D'.numCrossings)) :
    Submodule R (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  resolutionPart R D'.toUnorientedDiagram
    {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC} E

/-- The map `α` of `D`: tensoring with `1` on the small circle, from the resolution `110` of
the last three crossings to the resolution `010`.


-/
def unitMap : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D.toUnorientedDiagram → R) :=
  adjoinCircle R D.toUnorientedDiagram {M.crossingA, M.crossingB, M.crossingC}
    {M.crossingA, M.crossingB} {M.crossingB} (.inl (M.crossingB, M.t)) .one

/-- The map `α'` of `D'`: tensoring with `1` on the small circle, from the resolution `110` of
the last three crossings to the resolution `100`.


-/
def unitMap' : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  adjoinCircle R D'.toUnorientedDiagram
    {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC}
    {M.samePlace M.crossingA, M.samePlace M.crossingB} {M.samePlace M.crossingA}
    (M.slidPoint (.inl (M.crossingB, M.t))) .one

/-- The map `β` of `D`: `α` after the unsigned edge map from the resolution `100` to `110`.


-/
def correctionMap : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D.toUnorientedDiagram → R) :=
  M.unitMap R ∘ₗ crossingDifferential R D.toUnorientedDiagram M.crossingB

/-- The map `β'` of `D'`: `α'` after the unsigned edge map from the resolution `010` to `110`.


-/
def correctionMap' : (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  M.unitMap' R ∘ₗ crossingDifferential R D'.toUnorientedDiagram (M.samePlace M.crossingA)

/-- The identification of the resolution `100` of `D` with the resolution `010` of `D'`.


-/
def bigonTransfer : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  transferChains R {M.crossingA, M.crossingB, M.crossingC} {M.crossingA}
    {M.samePlace M.crossingA, M.samePlace M.crossingB, M.samePlace M.crossingC}
    {M.samePlace M.crossingB} M.samePlace M.bigonPoint

/-- The identification of the bracket of `D` with `c` resolved by `1` with that of `D'` with
`c'` resolved by `1`: these are diagrams that differ by an isotopy of the plane.


-/
def isotopyTransfer : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  transferChains R {M.crossingC} {M.crossingC} {M.samePlace M.crossingC}
    {M.samePlace M.crossingC} M.samePlace M.isotopyPoint

/-- The map `ρ` from the bracket of `D` to that of `D'`. For `x` in the resolution `100` and `y`
with `c` resolved by `1` it takes `x + β x + y` to `x' + β' x' + y'`, a prime on `x` or `y` meaning
the chain identified with it.


-/
def comparisonMap : (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
    (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  (LinearMap.id + M.correctionMap' R) ∘ₗ M.bigonTransfer R + M.isotopyTransfer R

end ReidemeisterThreeData

end Canon.LinkHomology
