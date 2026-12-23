/-
Lifting the legs of a Jacobi diagram to the sheets of a cover of one component of the skeleton.
-/
import Canon.Jacobi.SetLegs
import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.Cabling.Cable

/-!
# Lifting the legs at one component to a cover

The connected `n`-fold cover of an oriented circle is a circle again, which runs `n` times around
the first one.  A Jacobi diagram on the first circle is lifted to the second by choosing, for every
leg, one of the `n` points above its place.

## Main definitions

* `Published3.sheetLift`: the lifting of a diagram for given sheets of its legs;
* `Published3.sheetLiftSum`: the sum of all liftings.
-/

noncomputable section

namespace Published3

open Jacobi

variable {S : Type} [DecidableEq S]

/-- The **lifting** of a Jacobi diagram `D` to the connected `n`-fold cover of the component `s` of
its skeleton, for a choice `f` of one of the `n` sheets for every leg.  The graph of the diagram is
kept, and so are its legs on the other components.  The cover is a component that runs `n` times
along `s`, so that it meets the legs on the sheet `0` first, in their order on `s`, then those on
the sheet `1`, and so on.

See more: cdm-vassiliev-book p.265
Convention: the circle `s` is cut at a point, as in `Jacobi.TangleDiagram`, and the sheets are numbered from `0` in the order in which the cover runs through them; for an interval `s` the copies of `s` are joined end to end; the sheets of legs on other components play no part. -/
def sheetLift (D : TangleDiagram S) (s : S) {n : ℕ} (f : D.L → Fin n) : TangleDiagram S :=
  D.setLegs s (lapSort f (D.legs s))

/-- The ways to put the legs on the component `s` on `n` sheets; legs on other components, whose
sheets play no part, are given the sheet `0`. -/
def sheetChoices (D : TangleDiagram S) (s : S) (n : ℕ) [NeZero n] : Finset (D.L → Fin n) :=
  Finset.univ.filter fun f => ∀ l, l ∉ D.legs s → f l = 0

/-- The **sum of all liftings** of a Jacobi diagram to the connected `n`-fold cover of the component
`s` of its skeleton, in the space of Jacobi diagrams on a skeleton with components of the kinds `κ`.

See more: cdm-vassiliev-book p.265
Convention: for an interval `s` the copies of `s` are joined end to end. -/
def sheetLiftSum (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S) (n : ℕ) [NeZero n]
    (D : TangleDiagram S) : TangleSpace k κ :=
  ∑ f ∈ sheetChoices D s n, TangleSpace.of k κ (sheetLift D s f)

end Published3
