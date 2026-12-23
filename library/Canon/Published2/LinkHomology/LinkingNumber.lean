/-
Linking numbers of closed curves with the components of a link.
-/
import Canon.Published2.LinkHomology

/-!
# Linking numbers of closed curves

A closed curve in the complement of an oriented link in the 3-sphere winds around each component a
number of times, which is its linking number with the component.  The curve need not be embedded.

## Main definition

* `Published2.LinkHomology.linkingNumber L i γ`: the linking number of the closed curve `γ` with the
  `i`-th component of the link `L`.
-/

open scoped Manifold
open Metric

namespace Published2.LinkHomology

/-- The **linking number** of a closed curve `γ` in the complement of an oriented link `L` in the
3-sphere with the `i`-th component of `L`: the `i`-th coordinate of the class of `γ` in
`H₁(S³ − L) ≅ ℤⁿ`, where the standard vectors correspond to the positively oriented meridians.

See more: beke-hayden-tour-dimension-four p.6
Convention: the source has one component, `n = 1`, and a knot for `γ`; here `γ` may cross itself. -/
noncomputable def linkingNumber {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n) {x : L.complement}
    (γ : Path x x) : ℤ :=
  linkingEquiv L (Homology.hurewiczMap x
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))).toAdd i

end Published2.LinkHomology
