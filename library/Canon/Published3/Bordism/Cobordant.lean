/-
Cobordant manifolds and their classes.
-/
import Canon.Bordism.BordismGroup

/-!
# Cobordant manifolds

The classes of closed oriented manifolds of dimension `d` under the relation of being cobordant are
the elements of the oriented bordism group `Ω_d`, `BordismB.BordismGroup d`.

## Main definitions

* `Published3.AreCobordant`: two closed oriented manifolds are cobordant.
* `Published3.bordismClass`: the class of a closed oriented manifold in the oriented bordism group.
-/

namespace Published3

open BordismB

variable {d : ℕ}

/-- The closed oriented manifolds `M` and `N` of dimension `d` are **cobordant**: there is an
oriented bordism from `M` to `N`.

See more: lurie-classification-tft-cobordism-hypothesis p.50
See more: lurie-classification-tft-cobordism-hypothesis p.50
See more: freed-cobordism-hypothesis p.4
Convention: a bordism from `M` to `N` is a compact oriented manifold whose oriented boundary is `M` with the opposite orientation together with `N`; the second source has the other one of the two with the opposite orientation, which gives the same relation. -/
def AreCobordant (M N : ClosedOrientedManifold d) : Prop :=
  Nonempty (BordismB M N)

/-- The **class** `[M]` of the closed oriented manifold `M` in the oriented bordism group `Ω_d`.

See more: lurie-classification-tft-cobordism-hypothesis p.50
See more: lurie-classification-tft-cobordism-hypothesis p.50 -/
def bordismClass (M : ClosedOrientedManifold d) : BordismGroup d :=
  BordismGroup.mk M

end Published3
