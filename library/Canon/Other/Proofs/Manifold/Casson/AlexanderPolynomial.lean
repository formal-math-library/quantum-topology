import Canon.Other.Proofs.Knot.Concordance.KnotInHomologySphere

/-!
# The normalised Alexander polynomial of a knot in a homology sphere

Among the Alexander polynomials of a knot in an integral homology sphere, which agree up to units,
exactly one is symmetric and takes the value `1` at `1`; the Casson surgery formula uses it.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon

/-- The normalised Alexander polynomial of a knot `K` in a homology sphere `Y`: an Alexander
polynomial of it which is invariant under `T ↦ T⁻¹` and whose value at `T = 1` is `1`.

-/
def IsNormalizedAlexanderPolynomialIn (Y : Type*) [TopologicalSpace Y] (K : Set Y)
    (Δ : ℤ[T;T⁻¹]) : Prop :=
  IsAlexanderPolynomialIn Y K Δ ∧ LaurentPolynomial.invert Δ = Δ ∧
    LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ = 1

end Canon
