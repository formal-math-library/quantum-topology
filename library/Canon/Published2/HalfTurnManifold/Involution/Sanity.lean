/-
Tests of the involution of the half-turn manifold.
-/
import Canon.Lemmas.Links2.HalfTurnManifold.Involution
import Canon.Published2.HalfTurnManifold.Involution

/-!
# Tests of the involution of the half-turn manifold

The involution in coordinates; it has no fixed points, and is not a translation of the torus.
-/

namespace Published2.HalfTurnManifoldSanity

open HalfTurnManifold Manifold

/-- The involution in coordinates. -/
theorem involution_coordinates (x y z : ℝ) :
    involution (FlatTorus.proj !₂[x, y, z]) = FlatTorus.proj !₂[x + 1 / 2, -y, -z] :=
  involution_proj _

/-- The map is an involution. -/
theorem involution_involution (q : FlatTorus 3) : involution (involution q) = q :=
  involution.symm_apply_apply q

/-- The involution has no fixed points. -/
theorem involution_ne (q : FlatTorus 3) : involution q ≠ q :=
  involution_ne_self q

end Published2.HalfTurnManifoldSanity
