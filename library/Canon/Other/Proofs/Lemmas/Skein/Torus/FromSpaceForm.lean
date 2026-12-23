import Canon.Other.Proofs.Lemmas.Skein.Torus.Assembly
import Canon.Other.Proofs.Lemmas.Skein.Torus.Basis
import Canon.Other.Proofs.Lemmas.Skein.Torus.FreePresentation
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceForm
import Canon.Other.Proofs.Lemmas.Skein.Torus.Spanning

/-!
# The torus theorems from a linear form on the skein module of space

As the threaded curves span the skein algebra of the torus, a form on the skein module of space
that is one on the empty link makes them a basis at every parameter, which gives the isomorphism
with the symmetric quantum torus, the presentation and the centre of the torus.
-/

noncomputable section

open LaurentPolynomial
open scoped Manifold ContDiff

namespace Canon.Skein.Torus

variable {R : Type*} [CommRing R]

variable (A : Rˣ)
  (ε : SkeinModule (standardOrientation 3) ℤ[T;T⁻¹] laurentVariable →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹])
  (hε : ε (SkeinModule.mk (standardOrientation 3) ℤ[T;T⁻¹] laurentVariable
    (FramedLink.emptyLink _ _)) = 1)

include hε in
/-- The threaded curves and the empty link are independent at every parameter. -/
theorem linearIndependent_threadedFamily_of_spaceForm :
    LinearIndependent R (threadedFamily A) :=
  linearIndependent_threadedFamily (top_le_span_threadedFamily laurentVariable)
    (isSpaceForm_torusFormOfSpace ε hε) A

include hε in
/-- The skein algebra of the torus is the symmetric quantum torus. -/
theorem exists_algEquiv_symmetricSubalgebra_of_spaceForm :
    ∃ Υ : SkeinAlgebra orientation R A ≃ₐ[R] QuantumTorus.symmetricSubalgebra (A ^ 2),
      ∀ p q : ℤ, (Υ (threaded A p q) : QuantumTorus R (A ^ 2)) =
        QuantumTorus.symmetricMonomial A p q :=
  exists_algEquiv_symmetricSubalgebra (linearIndependent_threadedFamily_of_spaceForm A ε hε)
    (top_le_span_threadedFamily A)

include hε in
/-- The standard curves generate the punctured torus's skein algebra, filling the puncture is onto
with the ideal of the long element as kernel, and the capped curves present the torus's skein
algebra by the deformed commutators and the long relation. -/
theorem presentation_of_spaceForm :
    threeCurveSubalgebra A = ⊤ ∧ Function.Surjective (capping A) ∧
      RingHom.ker (capping A).toRingHom = (TwoSidedIdeal.span {longElement A}).asIdeal ∧
      Nonempty (SkeinAlgebra orientation R A ≃ₐ[R] SkeinAlgebra puncturedOrientation R A ⧸
        (TwoSidedIdeal.span {longElement A}).asIdeal) ∧
      Function.Surjective (cappedLift A) ∧
      RingHom.ker (cappedLift A).toRingHom =
        (TwoSidedIdeal.span (torusRelators A)).asIdeal := by
  obtain ⟨Υ, hΥ⟩ := exists_algEquiv_symmetricSubalgebra_of_spaceForm A ε hε
  exact ⟨threeCurveSubalgebra_eq_top (top_le_span_peripheralFamily A), capping_surjective R A,
    ker_capping (top_le_span_peripheralFamily A)
      (linearIndependent_threadedFamily_of_spaceForm A ε hε),
    nonempty_algEquiv_quotient_longElement (top_le_span_peripheralFamily A)
      (linearIndependent_threadedFamily_of_spaceForm A ε hε),
    cappedLift_surjective A, ker_cappedLift A Υ hΥ⟩

include hε in
/-- The two centres, given independence of the peripheral family on the punctured torus. -/
theorem centers_of_spaceForm [IsDomain R] (hA : ∀ n : ℕ, 0 < n → A ^ n ≠ 1)
    (hli : LinearIndependent R (peripheralFamily A)) :
    Subalgebra.center R (SkeinAlgebra orientation R A) = ⊥ ∧
      Subalgebra.center R (SkeinAlgebra puncturedOrientation R A) =
        Algebra.adjoin R {puncturedClass A boundaryLoop} := by
  obtain ⟨Υ, -⟩ := exists_algEquiv_symmetricSubalgebra_of_spaceForm A ε hε
  exact ⟨center_torusSkeinAlgebra hA Υ,
    center_puncturedSkeinAlgebra (top_le_span_peripheralFamily A) hli
      (linearIndependent_threadedFamily_of_spaceForm A ε hε) (center_torusSkeinAlgebra hA Υ)⟩

end Canon.Skein.Torus
