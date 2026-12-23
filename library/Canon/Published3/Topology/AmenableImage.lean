/-
Continuous maps whose image on fundamental groups is amenable.
-/
import Canon.Published2.InvariantMean
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Maps with amenable image

* `Published3.HasAmenableImage f`: the continuous map `f` carries the fundamental groups of its
  source onto amenable groups.
-/

namespace Published3

/-- The continuous map `f : X → Y` has **amenable image**: for every base point `x` of `X` the image
of the homomorphism `π₁(X, x) → π₁(Y, f x)` induced by `f` is an amenable group. The inclusion of a
subset of `Y` has amenable image exactly if the subset is amenable in the sense of Gromov.

See more: standard notion (Gromov, Volume and bounded cohomology, Section 3.1) -/
def HasAmenableImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  ∀ x, Published2.IsAmenable (FundamentalGroup.map f x).range

end Published3
