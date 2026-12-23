/-
The unit sphere as a closed oriented manifold.
-/
import Canon.Lemmas.Bordism.SphereLagrangian

/-!
# Spheres as closed oriented manifolds

## Main definitions

* `Published2.ClosedManifold.sphere n`: the unit sphere `Sⁿ` with its standard orientation.
-/

noncomputable section

namespace Published2.ClosedManifold

open BordismB

/-- The unit sphere `Sⁿ` of `ℝⁿ⁺¹` as a closed oriented manifold.  Its orientation is the standard
one, that of the boundary of the unit ball of `ℝⁿ⁺¹`.

See more: watanabe-smale-conjecture-disproof p.6
Convention: the outward normal comes first in the orientation of a boundary. -/
def sphere (n : ℕ) : ClosedOrientedManifold n :=
  ClosedOrientedManifold.sphere n

end Published2.ClosedManifold
