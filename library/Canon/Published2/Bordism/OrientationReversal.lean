/-
Orientation reversal of an oriented bordism.
-/
import Canon.Bordism.TimeReversal

/-!
# Orientation reversal of a bordism

Reversing the orientations of a bordism and of its two ends gives a bordism in the same direction:
a bordism from `M` to `N` becomes one from `M̄` to `N̄`. On the oriented bordism category this is an
involution, the one that unitary theories carry to complex conjugation.

## Main definitions

* `Published2.Bordism.orientationReversal W`: the bordism `W` with the opposite orientation, from
  `M̄` to `N̄`.
-/

noncomputable section

namespace Published2.Bordism

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}

/-- The **orientation reversal** `W̄` of the oriented bordism `W` from `M` to `N`: the same manifold
with the opposite orientation, the same incoming and the same outgoing end, as a bordism from `M̄`
to `N̄`, the two ends with their opposite orientations. It is obtained from the bordism from `N` to
`M` with the opposite orientation by turning the arrow of time around.

See more: standard textbooks -/
def orientationReversal (W : BordismB M N) : BordismB M.reverse N.reverse :=
  W.reverse.timeReversal

end Published2.Bordism

end
