/-
Laminations without curves of negative weight.
-/
import Canon.FockGoncharov.CanonicalA

/-!
# Positive laminations

The weights of the curves of an integral `A`-lamination are positive, except that the loops around
the holes of the surface may have any weight.  The laminations in which these loops have positive
weights too are the ordinary weighted multicurves on the surface.

## Main definition

* `Published2.Lamination.IsPositive l`: no curve of the lamination `l` has a negative weight.
-/

namespace Published2.Lamination

open FockGoncharov

variable {E : Type*} [Fintype E] [DecidableEq E] {Γ : TrivalentRibbonGraph E}

/-- The integral `A`-lamination `l` is **positive**: the weights of all its curves, including the
loops around the holes, are positive.

See more: fock-goncharov-moduli-local-systems p.192
Convention: only the loops around the holes are asked about, as the other curves of a lamination always have positive weights; a loop of weight zero is not a part of the lamination. -/
def IsPositive (l : ATropicalPoint Γ) : Prop :=
  ∀ d, 0 ≤ l.loopWeight d

end Published2.Lamination
