/-
The endomorphisms of the Habiro ring that replace `q` by a power.
-/
import Canon.Published3.HabiroRing.CyclotomicCompletion
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The Adams operations of the Habiro ring

The substitution `f(q) ↦ f(q^m)` of the polynomial ring `R[q]` maps `(q)_n` to
`(1 - q^m)(1 - q^(2m))⋯(1 - q^(nm))`, a multiple of `(q)_n`.  So it passes to the quotients
`R[q]/((q)_n)` and to their inverse limit, which for `R = ℤ` is the Habiro ring.

## Main definition

* `Published3.CyclotomicCompletion.expand R m`: the endomorphism `f(q) ↦ f(q^m)` of the inverse
  limit.
-/

noncomputable section

open Polynomial

namespace Published3.CyclotomicCompletion

variable (R : Type*) [CommRing R]

/-- The substitution of `q^m` for `q` maps the ideal `((q)_n)` into itself. -/
theorem qPochhammerIdeal_le_comap_expand (m n : ℕ) :
    qPochhammerIdeal R n ≤ (qPochhammerIdeal R n).comap (Polynomial.expand R m : R[X] →+* R[X]) := by
  rw [qPochhammerIdeal, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap,
    Ideal.mem_span_singleton, qPochhammer, map_prod]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [map_sub, map_one, map_pow, RingHom.coe_coe, expand_X, ← pow_mul, mul_comm, pow_mul]
  exact one_sub_dvd_one_sub_pow _ _

/-- The endomorphism of `R[q]/((q)_n)` induced by the substitution of `q^m` for `q`. -/
def expandQuotient (m n : ℕ) : R[X] ⧸ qPochhammerIdeal R n →+* R[X] ⧸ qPochhammerIdeal R n :=
  Ideal.quotientMap _ (Polynomial.expand R m : R[X] →+* R[X])
    (qPochhammerIdeal_le_comap_expand R m n)

/-- The substitution of `q^m` for `q` is compatible with the reductions. -/
theorem factor_expandQuotient (m : ℕ) {k n : ℕ} (h : qPochhammerIdeal R n ≤ qPochhammerIdeal R k)
    (y : R[X] ⧸ qPochhammerIdeal R n) :
    Ideal.Quotient.factor h (expandQuotient R m n y) =
      expandQuotient R m k (Ideal.Quotient.factor h y) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.factor_mk, expandQuotient, expandQuotient, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]

/-- The endomorphism `f(q) ↦ f(q^m)` of the inverse limit of the rings `R[q]/((q)_n)`, which for
`R = ℤ` is the Habiro ring: the Adams operation of index `m`.  On the quotient of index `n` it is
induced by the substitution of `q^m` for `q` in polynomials.

See more: standard notion (Garoufalidis, Scholze, Wheeler, Zagier, The Habiro ring of a number field)
Convention: the coefficients are in any commutative ring `R`, and `m` is any natural number; for `m = 0` the map is the evaluation at `q = 1`. -/
def expand (m : ℕ) : CyclotomicCompletion R →+* CyclotomicCompletion R :=
  (RingHom.pi fun n => (expandQuotient R m n).comp (proj R n)).codRestrict
    (cyclotomicCompletionSubring R) fun x k n h =>
      (factor_expandQuotient R m _ (proj R n x)).trans (congrArg (expandQuotient R m k) (x.2 k n h))

end Published3.CyclotomicCompletion
