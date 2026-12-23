import Canon.Hecke.Tower

/-!
# Change of coefficients in the Hecke algebra of type A

## Main definitions

* `Published2.HomflyCoefficients.heckeMap r`: the ring homomorphism of Hecke algebras that a
  homomorphism `r` of commutative rings induces.
-/

noncomputable section

namespace Published2.HomflyCoefficients

open HeckeAlgebraB

variable {R R' : Type*} [CommRing R] [CommRing R'] (r : R →+* R') {a b : R} {a' b' : R'}

/-- **Change of coefficients** in the Hecke algebra of type `A` on `n` strands, also called
specialisation: a homomorphism `r` of commutative rings that takes the coefficients `a`, `b` of the
quadratic relation `T i ^ 2 = a T i + b` to `a'`, `b'` induces the ring homomorphism that sends
every generator to the generator with the same number and applies `r` to the scalars.

See more: standard textbooks -/
def heckeMap (ha : r a = a') (hb : r b = b') (n : ℕ) :
    HeckeAlgebraB R a b n →+* HeckeAlgebraB R' a' b' n :=
  letI := Algebra.compHom (HeckeAlgebraB R' a' b' n) r
  (lift a b (T a' b') (fun i => by subst ha hb; exact T_mul_self (r a) (r b) i) (T_braid a' b')
    (T_comm a' b') : HeckeAlgebraB R a b n →ₐ[R] _).toRingHom

end Published2.HomflyCoefficients
