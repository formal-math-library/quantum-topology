import Canon.Subfactor.TraceExpectation

/-!
# Pimsner–Popa bases of a star-algebra over a star-subalgebra

Let `R` be a star-algebra with a faithful trace and `E` the conditional expectation of `R` onto a
star-subalgebra `S` that preserves the trace. A Pimsner–Popa basis of `R` over `S` is a finite
family in `R` along which every element of `R` expands with coefficients in `S`, and these
coefficients are values of `E`. The algebras need not be factors: `R` may be any algebra between two
levels of the Jones tower of a subfactor.

## Main definitions

* `Published.Subfactor.IsTraceBasis tr S R E b`: the family `b` is a basis of `R` over `S`.
-/

namespace Published.Subfactor

open _root_.Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- The finite family `b` of elements of the star-algebra `R` is a **Pimsner–Popa basis** of `R`
over its star-subalgebra `S`: for the conditional expectation `E` of `R` onto `S` that preserves the
faithful trace `tr` of `R`, every `x` in `R` is equal to `∑ i, b i * E (star (b i) * x)`.

See more: jones-penneys-embedding-theorem-finite p.3
Convention: the basis is an indexed finite family, and `R` is a star-algebra with a faithful trace, such as a finite von Neumann algebra. -/
structure IsTraceBasis (tr : B →ₗ[ℂ] ℂ) (S R : StarSubalgebra ℂ B) (E : B → B)
    {ι : Type*} [Fintype ι] (b : ι → B) : Prop where
  /-- The map `E` is the conditional expectation of `R` onto `S` that preserves the trace. -/
  isTraceExpectation : IsTraceExpectation tr S R E
  /-- The family lies in `R`. -/
  mem : ∀ i, b i ∈ R
  /-- Every element of `R` has its expansion. -/
  sum_mul_apply : ∀ x ∈ R, ∑ i, b i * E (star (b i) * x) = x

end Published.Subfactor
