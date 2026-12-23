import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.ProductOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Algebra.Group.End

/-!
# Mapping tori

The mapping torus of a diffeomorphism `f` of a closed oriented manifold `S` is the quotient of
`S × ℝ` by the action `n • (x, t) = (f ^ n x, t + n)` of the integers.

## Main definitions

* `Canon.IsMappingTorusProjection f π`: `π` is the quotient map of a mapping torus of `f`;
* `Canon.IsMappingTorus M f`: `M` is, as an oriented manifold, the mapping torus of `f`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {d : ℕ} {S : ClosedOrientedManifold d} {M : ClosedOrientedManifold (d + 1)}

/-- A map `π` exhibits `M` as the quotient of `S × ℝ` by `n • (x, t) = (f ^ n x, t + n)`: it is a
surjective local diffeomorphism, preserves orientation, and its fibres are the orbits. -/
def IsMappingTorusProjection (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S.carrier)
    (π : S.carrier × ℝ → M.carrier) : Prop :=
  Function.Surjective π ∧
    IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ, ℝ)) (𝓡 (d + 1)) ∞ π ∧
    IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real) M.orientation π ∧
    ∀ x y t s, π (x, t) = π (y, s) ↔
      ∃ n : ℤ, ((f.toEquiv : Equiv.Perm S.carrier) ^ n) x = y ∧ t + n = s

/-- The oriented manifold `M` is the mapping torus of the diffeomorphism `f` of the closed
oriented manifold `S`: the quotient of `S × ℝ` by `n • (x, t) = (f ^ n x, t + n)`.

-/
def IsMappingTorus (M : ClosedOrientedManifold (d + 1))
    (f : S.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ S.carrier) : Prop :=
  ∃ π : S.carrier × ℝ → M.carrier, IsMappingTorusProjection f π

end Canon

end
