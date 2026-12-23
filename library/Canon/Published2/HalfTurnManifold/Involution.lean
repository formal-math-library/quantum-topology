/-
The free involution of the three-torus whose quotient is the half-turn manifold.
-/
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The involution of the half-turn manifold

## Main definitions

* `Published2.HalfTurnManifold.involution`: the involution `(x, y, z) ↦ (x + 1/2, -y, -z)` of the
  torus `ℝ³ / ℤ³`.
-/

open Manifold

noncomputable section

namespace Published2.HalfTurnManifold

/-- The **involution** `(x, y, z) ↦ (x + 1/2, -y, -z)` of the torus `ℝ³ / ℤ³`.  It is induced by a
screw motion of `ℝ³` with a half-turn about the first coordinate axis, and has no fixed points.

See more: standard textbooks -/
def involution : Equiv.Perm (FlatTorus 3) :=
  Function.Involutive.toPerm
    (fun q => ![q 0 + ((1 / 2 : ℝ) : UnitAddCircle), -q 1, -q 2]) fun q => by
      have h : ((1 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = 0 := by
        rw [← AddCircle.coe_add, add_halves, AddCircle.coe_period]
      refine funext fun i => ?_
      fin_cases i
      · exact (add_assoc _ _ _).trans ((congrArg (q 0 + ·) h).trans (add_zero _))
      · exact neg_neg _
      · exact neg_neg _

end Published2.HalfTurnManifold
