/-
The quotient map onto the restricted unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.QuantumGroup.UnrolledPresentation
import Canon.Lemmas.QuantumSl2Unrolled.RestrictedHopf

/-!
# The restricted unrolled quantum group as a quotient

## Main definitions

* `Published2.UnrolledSl2.toRestricted k q r`: the quotient map that kills `E ^ r` and `F ^ r`.
-/

namespace Published2.UnrolledSl2

open QuantumSl2 Restricted

/-- The quotient map from the unrolled quantum group `U_q^H sl(2)` onto the restricted unrolled
quantum group `Ū_q^H sl(2)`, which is `U_q^H sl(2)` modulo the relations `E ^ r = F ^ r = 0`.  It is
the map of algebras that carries each of the generators `E`, `F`, `K`, `K⁻¹`, `H` to the generator
of the same name.

See more: costantino-geer-patureau-surgery-non-semisimple p.38
Convention: any field `k`, unit `q` and natural number `r`; the source has `k = ℂ`, `r ≥ 2` and `q = exp (π i / r)`. -/
noncomputable def toRestricted (k : Type*) [Field k] (q : kˣ) (r : ℕ) :
    QuantumGroup.UnrolledSl2 k q →ₐ[k] Restricted k q r :=
  QuantumGroup.UnrolledSl2.lift (gen .E) (gen .F) (gen .K) (gen .Kinv) (gen .H) HK HKinv HE_sub
    (HF_sub.trans (neg_smul (2 : k) (gen .F : Restricted k q r)).symm) KKinv KinvK KEKinv
    (by rw [← Units.val_inv_eq_inv_val]; exact KFKinv)
    (by rw [← Units.val_inv_eq_inv_val]; exact EF_sub)

end Published2.UnrolledSl2
