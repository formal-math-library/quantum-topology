import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.WRT.Basic

/-!
# Witten–Reshetikhin–Turaev invariants of three-manifolds

An oriented three-manifold takes the values of the framed links in the three-sphere whose surgery
is orientation-preservingly homeomorphic to it. That it takes one value only is a theorem, so
these are relations.
-/

noncomputable section

namespace Canon

namespace ClosedOrientedManifold

variable (M : ClosedOrientedManifold 3)

/-- The oriented manifold is orientation-preservingly homeomorphic to the result of surgery on
the framed link.

-/
def IsPresentedBy (L : SpatialFramedLink) : Prop :=
  ∃ N : ClosedOrientedManifold 3,
    L.IsSurgeryPresentation N.orientation ∧ AreOrientedHomeomorphic N.orientation M.orientation

/-- `x` is a value `θ_p` of the oriented manifold at a primitive `2p`-th root of unity `A = a`,
`p ≥ 3`, odd or even: the value of some framed link in the three-sphere whose surgery is
homeomorphic to it, orientations preserved.

-/
def IsThetaInvariant (p : ℕ) (a : ℂˣ) (x : ℂ) : Prop :=
  (3 ≤ p ∧ IsPrimitiveRoot (a : ℂ) (2 * p)) ∧
    ∃ L : SpatialFramedLink, M.IsPresentedBy L ∧ L.IsThetaValue p a x

/-- `x` is a value `τ_ζ` of the oriented manifold, for a quarter root `z` of `ζ` that is a
primitive `4r`-th root of unity: it is `1` for `r = 1`, that is `ζ = 1`, and for `r ≥ 2` the value
of some framed link in the three-sphere whose surgery is homeomorphic to it, orientations
preserved.

-/
def IsWRTInvariant (r : ℕ) (z : ℂˣ) (x : ℂ) : Prop :=
  (1 ≤ r ∧ IsPrimitiveRoot (z : ℂ) (4 * r)) ∧
    ∃ L : SpatialFramedLink, M.IsPresentedBy L ∧ if r = 1 then x = 1 else L.IsWRTValue r z x

/-- `x` is a value of the `SO(3)` Reshetikhin–Turaev invariant `⟨M⟩'_r` of the oriented manifold,
`r ≥ 3` odd and `A = a` a primitive `2r`-th root of unity: the value `⟨·⟩'_r` of some framed link
in the three-sphere whose surgery is homeomorphic to it, orientations preserved.

-/
def IsSO3RTInvariant (r : ℕ) (a : ℂˣ) (x : ℂ) : Prop :=
  (3 ≤ r ∧ Odd r ∧ IsPrimitiveRoot (a : ℂ) (2 * r)) ∧
    ∃ L : SpatialFramedLink, M.IsPresentedBy L ∧ L.IsSO3RTValue r a x

end ClosedOrientedManifold

end Canon
