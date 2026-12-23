/-
The canonical map from Laurent polynomials to the Habiro ring.
-/
import Canon.Published3.HabiroRing.CyclotomicCompletion
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring

/-!
# Laurent polynomials in the Habiro ring

The element `q` of the Habiro ring, the inverse limit of the rings `ℤ[q]/((q)_n)`, is invertible,
with inverse `∑ₙ qⁿ (q)_n`.  Hence the canonical map from `ℤ[q]` to the Habiro ring extends to the
ring `ℤ[q, q⁻¹]` of Laurent polynomials.  The same holds for coefficients in any commutative ring.

## Main definition

* `Published3.CyclotomicCompletion.ofLaurent R`: the ring homomorphism from `R[q, q⁻¹]` to the
  inverse limit of the rings `R[q]/((q)_n)`.
-/

noncomputable section

open Polynomial LaurentPolynomial

namespace Published3.CyclotomicCompletion

variable (R : Type*) [CommRing R]

/-- The telescoping sum `q ∑_{k < n} q^k (q)_k = 1 - (q)_n`. -/
theorem X_mul_sum_eq (n : ℕ) :
    X * ∑ k ∈ Finset.range n, X ^ k * qPochhammer R k = 1 - qPochhammer R n := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, qPochhammer, qPochhammer, Finset.prod_range_succ]
    ring

/-- The element `q` of the completion times the series `∑ₙ qⁿ (q)_n` is `1`. -/
theorem q_mul_series : q R * series (fun n => X ^ n) = 1 :=
  Subtype.ext <| funext fun n => Ideal.Quotient.eq.mpr <| by
    change X * ∑ k ∈ Finset.range n, X ^ k * qPochhammer R k - 1 ∈ _
    rw [X_mul_sum_eq, sub_sub_cancel_left]
    exact neg_mem (Ideal.mem_span_singleton_self _)

/-- The element `q` of the completion of `R[q]` as a unit; its inverse is `∑ₙ qⁿ (q)_n`. -/
def qUnit : (CyclotomicCompletion R)ˣ :=
  ⟨q R, series fun n => X ^ n, q_mul_series R, (mul_comm _ _).trans (q_mul_series R)⟩

/-- The canonical ring homomorphism from the ring `R[q, q⁻¹]` of Laurent polynomials to the inverse
limit of the rings `R[q]/((q)_n)`, which for `R = ℤ` is the Habiro ring.  It extends the canonical
map from `R[q]`, and is defined because `q` is invertible in the inverse limit.

See more: standard notion (Habiro, Cyclotomic completions of polynomial rings)
Convention: the coefficients are in any commutative ring `R`, and the Habiro ring is the case `R = ℤ`. -/
def ofLaurent : R[T;T⁻¹] →+* CyclotomicCompletion R :=
  LaurentPolynomial.eval₂ ((toCyclotomicCompletion R).comp C) (qUnit R)

end Published3.CyclotomicCompletion
