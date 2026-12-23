import Canon.Published3.Soergel.HochschildMap

/-!
# Isomorphic bimodules have isomorphic Hochschild cohomology

An isomorphism between graded bimodules over a polynomial ring induces an isomorphism between their
Hochschild cohomologies, with the shifts of degree of the isomorphism.

## Main definition

* `Published3.hochschildCohomologyCongr he he' ha hb j`: the induced isomorphism.
-/

noncomputable section

namespace Published3

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n} {p q : ℤ}

/-- The **isomorphism of Hochschild cohomologies** `HH^{a,j}(M^b) ≃ HH^{a',j}(N^b')` induced by an
isomorphism `e` of graded bimodules from `M` to `N`, which may shift both degrees: `a' = a + p` and
`b' = b + q`. It is the map induced by `e`, and its inverse is induced by the inverse of `e`.

See more: hogancamp-mellit-torus-link-homology p.9
See more: khovanov-triply-graded p.3
Convention: the isomorphism may shift both degrees, and no sign is put in for the homological one. -/
def hochschildCohomologyCongr {e : M.carrier ≃ₗ[k] N.carrier}
    (he : IsBimodHom M N p q e.toLinearMap) (he' : IsBimodHom N M (-p) (-q) e.symm.toLinearMap)
    {a a' b b' : ℤ} (ha : a + p = a') (hb : b + q = b') (j : ℤ) :
    M.hochschildCohomology a j b ≃ₗ[k] N.hochschildCohomology a' j b' :=
  LinearEquiv.ofLinearMap (hochschildCohomologyMap he ha hb j)
    (hochschildCohomologyMap he' (by rw [← ha, add_neg_cancel_right])
      (by rw [← hb, add_neg_cancel_right]) j)
    (Submodule.linearMap_qext _ (LinearMap.ext fun φ => congrArg Submodule.Quotient.mk
      (Subtype.ext (funext fun I => e.apply_symm_apply (φ.1 I)))))
    (Submodule.linearMap_qext _ (LinearMap.ext fun φ => congrArg Submodule.Quotient.mk
      (Subtype.ext (funext fun I => e.symm_apply_apply (φ.1 I)))))

end Published3
