/-
Bordisms each component of which meets the outgoing, or the incoming, boundary.
-/
import Canon.Bordism.Ends

/-!
# Bordisms with positive boundary

A component of a bordism may have incoming boundary, outgoing boundary, both or neither. The
bordisms whose components all have outgoing boundary are closed under composition and form the
positive boundary subcategory of the bordism category; those whose components all have incoming
boundary form the subcategory of non-compact bordisms.

## Main definitions

* `Published2.PositiveBoundary.HasPositiveBoundary W`: every component of the bordism `W` has
  outgoing boundary.
* `Published2.PositiveBoundary.HasIncomingBoundary W`: every component of the bordism `W` has
  incoming boundary.
-/

namespace Published2.PositiveBoundary

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m}

/-- The bordism `W` from `M` to `N` has **positive boundary**: every connected component of `W` has
non-empty outgoing boundary. In other words, the map from the components of `N` to those of `W` is
surjective.

See more: gmtw-homotopy-type-cobordism p.22 -/
def HasPositiveBoundary (W : BordismB M N) : Prop :=
  ∀ x : W.carrier, ∃ y : N.carrier, W.outEnd y ∈ connectedComponent x

/-- The bordism `W` from `M` to `N` is **non-compact**, in the sense of the theory of field
theories: every connected component of `W` has non-empty incoming boundary. In other words, the map
from the components of `M` to those of `W` is surjective.

See more: haioun-wrt-boundary-crane-yetter p.15 ; haioun-wrt-boundary-crane-yetter p.36 -/
def HasIncomingBoundary (W : BordismB M N) : Prop :=
  ∀ x : W.carrier, ∃ y : M.carrier, W.inEnd y ∈ connectedComponent x

end Published2.PositiveBoundary
