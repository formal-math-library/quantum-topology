/-
Free involutions of closed manifolds.
-/
import Canon.Bordism.Unoriented.Basic

/-!
# Free involutions

## Main definitions

* `Published2.FreeInvolution X`: the smooth involutions without fixed points of a closed manifold
  `X`.
-/

noncomputable section

namespace Published2

open scoped Manifold ContDiff
open Unoriented.BordismB

/-- A **free involution** of the closed manifold `X`: a smooth map `ν` from `X` to itself with
`ν (ν x) = x` and `ν x ≠ x` for every point `x`.

See more: standard textbooks -/
structure FreeInvolution {m : ℕ} (X : ClosedManifold m) where
  /-- The map. -/
  toFun : X.carrier → X.carrier
  contMDiff : ContMDiff (𝓡 m) (𝓡 m) ∞ toFun
  involutive : Function.Involutive toFun
  ne_self : ∀ x, toFun x ≠ x

end Published2
