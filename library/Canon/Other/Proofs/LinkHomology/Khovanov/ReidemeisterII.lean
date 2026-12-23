import Canon.Other.Proofs.Knot.Diagram.Reidemeister
import Canon.Other.Proofs.LinkHomology.Khovanov.Resolution

/-!
# A second Reidemeister move with ordered crossings

For the invariance of Khovanov homology under the second move one needs more than the relation
between two codes: the two new crossings come last in the order, their names are fixed by which
resolution cuts off the small circle, and the diagram in which the other mixed resolution is
taken is identified with the original one, free circles included.
-/

namespace Canon.LinkHomology

/-- Among `n + 2` crossings, the one numbered as the given one of `n`. -/
def oldCrossing {n m : ℕ} (h : n + 2 = m) (c : Fin n) : Fin m := Fin.cast h (c.castAdd 2)

/-- Among `n + 2` crossings, the first or second of the last two. -/
def newCrossing {n m : ℕ} (h : n + 2 = m) (k : Fin 2) : Fin m := Fin.cast h (Fin.natAdd n k)

/-- A second Reidemeister move from `D` to `D'` with ordered crossings: `D'` has the crossings of
`D`, in their order and with their signs, followed by two crossings `a` and `b` that are the
corners of a removable bigon; the bigon is cut off as a small circle when `a` gets the `1`- and
`b` the `0`-smoothing; erasing `a` and `b` gives `D`; and a point is chosen on the circle that
each free circle of `D` becomes when `a` gets the `0`- and `b` the `1`-smoothing, so that these
are exactly the circles there that meet no crossing of `D`.


-/
structure ReidemeisterTwoData (D D' : LinkDiagram) where
  /-- Exactly two crossings are added. -/
  numCrossings_eq : D.numCrossings + 2 = D'.numCrossings
  /-- The slot of the crossing `a` at which one side of the bigon starts. -/
  s : Fin 4
  /-- The slot of the crossing `b` at which that side ends. -/
  t : Fin 4
  /-- That side is under at `a`, which puts the small circle in the `1`-smoothing of `a`. -/
  s_even : (s : ℕ) % 2 = 0
  /-- The crossings `a` and `b` are the corners of a removable bigon. -/
  isBigon : D'.IsBigon (newCrossing numCrossings_eq 0) (newCrossing numCrossings_eq 1) s t
  /-- Erasing `a` and `b` gives `D`. -/
  isErasure : D'.IsErasure {(newCrossing numCrossings_eq 0), (newCrossing numCrossings_eq 1)}
    D.toUnorientedDiagram (oldCrossing numCrossings_eq)
  /-- The crossings of `D` keep their signs. -/
  isPositive_eq : ∀ c : Fin D.numCrossings, D.isPositive c = D'.isPositive (oldCrossing numCrossings_eq c)
  /-- A point of `D'` on what each free circle of `D` becomes. -/
  freeCircle : Fin D.numFreeCircles → MarkedPoint D'.toUnorientedDiagram
  /-- Different free circles become different circles. -/
  freeCircle_injective :
    Function.Injective fun k => markedCircle (freeCircle k) {(newCrossing numCrossings_eq 1)}
  /-- The free circles become the circles that pass through no crossing of `D`. -/
  freeCircle_range : ∀ C : D'.Circle {(newCrossing numCrossings_eq 1)},
    (∃ k, markedCircle (freeCircle k) {(newCrossing numCrossings_eq 1)} = C) ↔
      ∀ (c : Fin D.numCrossings) (x : Fin 4), D'.circleThrough _ ((oldCrossing numCrossings_eq c), x) ≠ C

namespace ReidemeisterTwoData

variable {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')

/-- A crossing of `D` as a crossing of `D'`, keeping its place in the order. -/
def old (c : Fin D.numCrossings) : Fin D'.numCrossings :=
  oldCrossing M.numCrossings_eq c

/-- The first new crossing `a`, the one after all crossings of `D`.

-/
def crossingA : Fin D'.numCrossings :=
  newCrossing M.numCrossings_eq 0

/-- The second new crossing `b`, the last one.

-/
def crossingB : Fin D'.numCrossings :=
  newCrossing M.numCrossings_eq 1

/-- The part of the bracket of `D'` in which the new crossings are resolved as `E` says.

-/
def part (R : Type*) [CommRing R] (E : Finset (Fin D'.numCrossings)) :
    Submodule R (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  resolutionPart R D'.toUnorientedDiagram {M.crossingA, M.crossingB} E

/-- The identification of the bracket of `D` with the part of `D'` in which `a` has the `0`- and
`b` the `1`-smoothing.

-/
def transfer (R : Type*) [CommRing R] :
    (KhovanovGenerator D.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  transferChains R ∅ ∅ {M.crossingA, M.crossingB} {M.crossingB} M.old
    (mapPoint M.old M.freeCircle)

/-- Tensoring with `ℓ` on the small circle: from the part in which `a` and `b` both have the
`1`-smoothing to the part in which only `a` has it.


-/
def onSmallCircle (R : Type*) [CommRing R] (ℓ : KhovanovLabel) :
    (KhovanovGenerator D'.toUnorientedDiagram → R) →ₗ[R]
      (KhovanovGenerator D'.toUnorientedDiagram → R) :=
  adjoinCircle R D'.toUnorientedDiagram {M.crossingA, M.crossingB}
    {M.crossingA, M.crossingB} {M.crossingA} (.inl (M.crossingA, M.s)) ℓ

end ReidemeisterTwoData

end Canon.LinkHomology
