/-
The plethystic substitution of (1 - q) X for the alphabet of a symmetric function.
-/
import Canon.Published2.SymmetricFunction.Omega
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The plethystic substitution of `(1 - q) X`

In plethystic notation `f[(1 - q) X]` is the symmetric function in which each power sum `p_k` of `f`
is multiplied by `1 - q^k`.  The series of the complete functions is multiplied by the series of the
elementary ones at `-q`, so the substitution makes sense over any commutative ring.

## Main definitions

* `Published2.SymmetricFunction.oneSub R q`: the homomorphism `f ↦ f[(1 - q) X]`.
* `Published2.SymmetricFunction.oneSubSeries R`: its extension to power series in `q`.
-/

noncomputable section

namespace Published2.SymmetricFunction

open Finset

/-- The **plethystic substitution** `f ↦ f[(1 - q) X]` on the symmetric functions over `R`, for an
element `q` of a commutative algebra `S` over their ring: the homomorphism that sends the complete
function `h_k` to `∑ (-q)^j e_j h_(k-j)`, the sum over `0 ≤ j ≤ k`.  It multiplies the power sum
`p_k` by `1 - q^k`.

See more: standard textbooks
Convention: symmetric functions are polynomials in `h₁, h₂, …`, the variable with index `m` standing for `h_(m+1)`; `q` may be a scalar in `R`, or the variable when `S` is the ring of polynomials or of power series over the symmetric functions. -/
def oneSub (R : Type*) [CommRing R] {S : Type*} [CommRing S] [Algebra (MvPolynomial ℕ R) S]
    (q : S) : MvPolynomial ℕ R →+* S :=
  MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial ℕ R) S).comp MvPolynomial.C) fun m =>
    ∑ j ∈ range (m + 2), (-q) ^ j * algebraMap (MvPolynomial ℕ R) S
      (elementary R j * SymmetricFunction.complete R ((m : ℤ) + 1 - j))

/-- The sum over four numbers with a given sum, with the middle two exchanged. -/
private theorem sum_antidiagonal_exchange {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → M) :
    ∑ p ∈ antidiagonal n, ∑ r ∈ antidiagonal p.1, ∑ s ∈ antidiagonal p.2, f r.1 r.2 s.1 s.2 =
      ∑ p ∈ antidiagonal n, ∑ r ∈ antidiagonal p.1, ∑ s ∈ antidiagonal p.2,
        f r.1 s.1 r.2 s.2 := by
  simp only [sum_sigma']
  refine sum_nbij'
    (fun x => ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), (x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2)⟩)
    (fun x => ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), (x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2)⟩)
    ?_ ?_ ?_ ?_ ?_ <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ <;> simp <;> omega

/-- The plethystic substitution `F ↦ F[(1 - q) X]` on power series in `q` whose coefficients are
symmetric functions: it sends `∑ F_l q^l` to `∑ F_l[(1 - q) X] q^l`, where the double series is
collected by the powers of `q`.

See more: standard textbooks -/
def oneSubSeries (R : Type*) [CommRing R] :
    PowerSeries (MvPolynomial ℕ R) →+* PowerSeries (MvPolynomial ℕ R) where
  toFun F := PowerSeries.mk fun n => ∑ p ∈ antidiagonal n,
    PowerSeries.coeff p.2 (oneSub R PowerSeries.X (PowerSeries.coeff p.1 F))
  map_zero' := by ext; simp
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, sum_eq_single (0, n)]
    · simp
    · rintro ⟨a, b⟩ h h'
      rw [PowerSeries.coeff_one, if_neg, map_zero, map_zero]
      rintro rfl
      exact h' (by simpa using h)
    · simp
  map_add' F G := by ext; simp [sum_add_distrib]
  map_mul' F G := by
    ext n
    simp only [PowerSeries.coeff_mul, PowerSeries.coeff_mk, map_sum, map_mul, sum_mul_sum]
    rw [← sum_antidiagonal_exchange n fun a b c d =>
      PowerSeries.coeff c (oneSub R PowerSeries.X (PowerSeries.coeff a F)) *
        PowerSeries.coeff d (oneSub R PowerSeries.X (PowerSeries.coeff b G))]

end Published2.SymmetricFunction

end
