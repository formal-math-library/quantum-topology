import Canon.Lemmas.Soergel.Hochschild
import Canon.Published3.Soergel.HochschildCongr

/-!
# Tests for the isomorphisms of Hochschild cohomology

* the isomorphism and its inverse are the maps induced by the isomorphism and its inverse;
* in Hochschild degree zero it is the isomorphism of bimodules, on invariant elements;
* a shift of the complex shifts its Hochschild cohomology.
-/

namespace Published3.HochschildCongrSanity

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- An isomorphism induces the same map as the homomorphism that it is, and the inverse of this map
is induced by the inverse isomorphism. -/
theorem congr_apply {M N : BimoduleComplex k n} {p q : ℤ} {e : M.carrier ≃ₗ[k] N.carrier}
    (he : IsBimodHom M N p q e.toLinearMap) (he' : IsBimodHom N M (-p) (-q) e.symm.toLinearMap)
    (a j b : ℤ) :
    (∀ x, hochschildCohomologyCongr he he' rfl rfl j x =
        hochschildCohomologyMap he (a := a) (b := b) rfl rfl j x) ∧
      ∀ y, (hochschildCohomologyCongr he he' (a := a) (b := b) rfl rfl j).symm y =
        hochschildCohomologyMap he' (by ring) (by ring) j y :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- In Hochschild degree zero the induced isomorphism is `e` itself, on the elements on which both
actions agree. -/
theorem congr_zero_degree {M N : BimoduleComplex k n} {p q : ℤ} {e : M.carrier ≃ₗ[k] N.carrier}
    (he : IsBimodHom M N p q e.toLinearMap) (he' : IsBimodHom N M (-p) (-q) e.symm.toLinearMap)
    {a a' b b' : ℤ} (ha : a + p = a') (hb : b + q = b') (x : M.hochschildCohomology a 0 b) :
    (N.hochschildCohomologyZeroEquiv a' b' (hochschildCohomologyCongr he he' ha hb 0 x) :
      N.carrier) = e (M.hochschildCohomologyZeroEquiv a b x) := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a 0 b x
  rfl

/-- The shift of a complex by the bidegree `(p, q)` shifts Hochschild cohomology. -/
theorem congr_shift (M : BimoduleComplex k n) (p q a j b : ℤ) :
    Nonempty (M.hochschildCohomology a j b ≃ₗ[k]
      (M.shift p q).hochschildCohomology (a + p) j (b + q)) := by
  have h : IsBimodHom M (M.shift p q) p q (LinearEquiv.refl k M.carrier).toLinearMap :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun a b m hm => by
      change m ∈ M.piece (a + p - p) (b + q - q)
      rwa [add_sub_cancel_right, add_sub_cancel_right]⟩
  exact ⟨hochschildCohomologyCongr h
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ hm => hm⟩ rfl rfl j⟩

end Published3.HochschildCongrSanity
