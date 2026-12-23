import Canon.Lemmas.Links3.Braid.HurwitzMove
import Canon.Lemmas.Links3.Seifert.SphereOrbifold

/-!
# Half twists of a sphere with cone points

On a sphere with `n` cone points, all of the same order `k`, the half twist that exchanges two
neighbouring cone points induces an automorphism of the orbifold fundamental group. On the loops
round the cone points it is the Hurwitz move.

## Main definitions

* `Published3.Seifert.halfTwist i`: the automorphism of the half twist.
-/

namespace Published3.Seifert

open Quandle

variable {n k : ℕ}

/-- The endomorphism that sends the tuple of the loops round the cone points to its Hurwitz move at
the places `i` and `i + 1`. -/
def twistHom (i : Fin (n - 1)) :
    OrbifoldGroup true 0 (fun _ : Fin n => k) →* OrbifoldGroup true 0 fun _ : Fin n => k :=
  sphereLift (hurwitzMove (Conj _) i (coneLoop _)) (hurwitzMove_pow i coneLoop_pow)
    ((prod_hurwitzMove i _).trans prod_coneLoop)

/-- The endomorphism that sends the tuple of the loops round the cone points to its inverse Hurwitz
move at the places `i` and `i + 1`. -/
def untwistHom (i : Fin (n - 1)) :
    OrbifoldGroup true 0 (fun _ : Fin n => k) →* OrbifoldGroup true 0 fun _ : Fin n => k :=
  sphereLift ((hurwitzMove (Conj _) i).symm (coneLoop _)) (hurwitzMove_symm_pow i coneLoop_pow)
    ((prod_hurwitzMove_symm i _).trans prod_coneLoop)

/-- `untwistHom i` is a left inverse of `twistHom i`. -/
theorem untwistHom_comp_twistHom (i : Fin (n - 1)) :
    (untwistHom i).comp (twistHom i) =
      MonoidHom.id (OrbifoldGroup true 0 fun _ : Fin n => k) :=
  sphere_hom_ext fun j => by
    have h := congrFun (map_hurwitzMove (untwistHom (k := k) i) i (coneLoop _)) j
    simp only [untwistHom, sphereLift_coneLoop] at h
    rw [MonoidHom.comp_apply, twistHom, sphereLift_coneLoop]
    exact h.trans (congrFun ((hurwitzMove (Conj _) i).apply_symm_apply (coneLoop _)) j)

/-- `untwistHom i` is a right inverse of `twistHom i`. -/
theorem twistHom_comp_untwistHom (i : Fin (n - 1)) :
    (twistHom i).comp (untwistHom i) =
      MonoidHom.id (OrbifoldGroup true 0 fun _ : Fin n => k) :=
  sphere_hom_ext fun j => by
    have h := congrFun (map_hurwitzMove_symm (twistHom (k := k) i) i (coneLoop _)) j
    simp only [twistHom, sphereLift_coneLoop] at h
    rw [MonoidHom.comp_apply, untwistHom, sphereLift_coneLoop]
    exact h.trans (congrFun ((hurwitzMove (Conj _) i).symm_apply_apply (coneLoop _)) j)

/-- The automorphism of the orbifold fundamental group of a sphere with `n` cone points of order `k`
that is induced by the half twist exchanging the cone points `i` and `i + 1`. It sends the tuple of
the loops `a_j` round the cone points to its Hurwitz move: `a_i ↦ a_i a_{i+1} a_i⁻¹` and
`a_{i+1} ↦ a_i`, and it fixes the other loops.

See more: standard textbooks
Convention: the cone points are counted from 0 and the loops multiply to 1 in this order; the half twist turns the way in which `a_{i+1} ↦ a_i`, the other way gives the inverse. -/
def halfTwist (i : Fin (n - 1)) : MulAut (OrbifoldGroup true 0 fun _ : Fin n => k) :=
  (twistHom i).toMulEquiv (untwistHom i) (untwistHom_comp_twistHom i) (twistHom_comp_untwistHom i)

end Published3.Seifert
