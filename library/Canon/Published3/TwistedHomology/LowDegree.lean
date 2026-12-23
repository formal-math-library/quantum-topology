/-
Homology with local coefficients in degrees zero and one is the homology of the fundamental group.
-/
import Canon.AlgebraicTopology.LocalCoefficients.Homology
import Canon.Lemmas.Links3.TwistedHomology.LowDegree

/-!
# Homology of a space and of its fundamental group in low degrees

In the degrees zero and one the homology of a space with local coefficients is the homology of its
fundamental group.

## Main definition

* `Published3.lowDegreeHomologyIso`: the canonical isomorphism between the two.
-/

universe u

open CategoryTheory Published3.TwistedHomology

noncomputable section

namespace Published3

/-- Let `X` be a space with base point `x₀`, and `A` a representation of its fundamental group `π`.
For `n = 0` and `n = 1` this is the *canonical isomorphism between the group homology `H_n(π; A)`
and the homology `H_n(X; A)` of `X` with local coefficients*.  The singular chains of the universal
cover, with the deck transformations, are a complex of projective representations of `π`, so there
is a map from them to the bar resolution of `π` that preserves the augmentations.  The isomorphism
is the inverse of the map from `H_n(X; A)` to `H_n(π; A)` that it induces, which does not depend on
the choice.

See more: friedl-vidussi-twisted-alexander-fibered p.16
See more: standard textbooks -/
def lowDegreeHomologyIso {k X : Type u} [CommRing k] [TopologicalSpace X] {x₀ : X}
    (A : Rep.{u} k (FundamentalGroup X x₀)) (n : ℕ) (hn : n ≤ 1) :
    groupHomology A n ≅ AlgebraicTopology.localCoefficientHomology k X x₀ A n :=
  haveI := isIso_toGroupHomology A n hn
  (asIso (toGroupHomology A n)).symm

end Published3

end
