/-
The connected cabling operation on spaces of Jacobi diagrams.
-/
import Canon.Lemmas.Links3.Jacobi.SheetLift

/-!
# Connected cabling of Jacobi diagrams

## Main definition

* `Published3.connectedCabling`: the pull-back of Jacobi diagrams to the connected `n`-fold cover of
  one component of the skeleton.
-/

noncomputable section

namespace Published3

open Jacobi

/-- The **connected cabling operation** `ψ⁽ⁿ⁾` at a component `s` of the skeleton: the pull-back of
Jacobi diagrams to the connected `n`-fold cover of `s`.  It sends a diagram to the sum of all its
liftings, in which every leg at `s` is put on one of the `n` points above its place.  The other
components are kept.

See more: bar-natan-le-thurston-wheels p.14
See more: cdm-vassiliev-book p.265
Convention: `1 ≤ n`; besides circles, `s` may be an interval, whose `n` copies are then joined end to end. -/
def connectedCabling (k : Type*) [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind) (s : S)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (n : ℕ) [NeZero n] :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  TangleSpace.lift (sheetLiftSum k κ s n) (SheetLift.liftSum_iso hs) SheetLift.liftSum_swapSlots
    SheetLift.liftSum_ihx SheetLift.liftSum_stu fun D t ℓ ht hℓ =>
      SheetLift.liftSum_link D t ℓ (fun h => by rcases hs with hs | hs <;> simp [h, hs] at ht) ht hℓ

end Published3
