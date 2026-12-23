import Canon.Other.Proofs.Lemmas.HopfAlgebra.RibbonIntegral
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Reversal

/-!
# Invariance of the evaluation of closed diagrams by ad-invariant functionals

The evaluation of a closed diagram by an ad-invariant functional on a ribbon Hopf algebra is
unchanged by the Turaev moves of oriented framed diagrams, so it is an invariant of oriented
framed links. For an ad-invariant left integral of a finite-dimensional algebra it does not
depend on the orientations of the components either.
-/

noncomputable section

namespace Canon

open SlicedTangle BeadCalculus HopfAlgebra

universe u u'

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
  {R : TensorProduct k H H} {v : H}

/-- Closed diagrams joined by Turaev moves have the same evaluation by an ad-invariant
functional. -/
theorem adInvariantEvaluation_eq_of_equivalent (hv : IsRibbonElement R v) {χ : H →ₗ[k] k}
    (hχ : IsAdInvariant χ) {κ : Type u} {d d' : SlicedTangle κ (NoCoupon κ) [] []}
    (h : Equivalent d d') :
    adInvariantEvaluation hv χ hχ d = adInvariantEvaluation hv χ hχ d' := by
  rw [← value_eq_adInvariantEvaluation hv hχ d, ← value_eq_adInvariantEvaluation hv hχ d']
  exact value_eq_of_equivalent hv (circleFunctional_cyclic hv hχ) h rfl
    ⟨by simp, by simp, by simp⟩

variable {F A : Type*} [Field F] [Ring A] [HopfAlgebra F A] [FiniteDimensional F A]
  {S : TensorProduct F A A} {r : A}

omit [FiniteDimensional F A] in
/-- For an ad-invariant `χ` with `χ (S x) = χ (x G⁻²)` the functional `χ (G⁻¹ ·)` on a circle is
unchanged by the antipode. -/
theorem circleFunctional_antipode_of (hv : IsRibbonElement S r) {χ : A →ₗ[F] F}
    (had : IsAdInvariant χ) (hS : ∀ x, χ (antipode F x) =
      χ (x * (antipode F (balancedElement hv) * antipode F (balancedElement hv)))) (a : A) :
    χ (antipode F (balancedElement hv) * antipode F a) =
      χ (antipode F (balancedElement hv) * a) := by
  have hg := (isPivotalElement_balancedElement hv).isGroupLikeElem
  have h := circleFunctional_cyclic hv had (balancedElement hv)
    (a * antipode F (balancedElement hv))
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    hg.antipode_mul_cancel, one_mul] at h
  rw [mul_assoc (_ * a) (antipode F _), hg.antipode_mul_cancel, mul_one] at h
  rw [← antipode_mul_antidistrib, hS, mul_assoc a, ← mul_assoc
    (balancedElement hv), hg.mul_antipode_cancel, one_mul, h]

/-- The evaluation by an ad-invariant left integral of a finite-dimensional ribbon Hopf algebra
does not depend on the directions of the circles. -/
theorem adInvariantEvaluation_eq_of_isLeftIntegral (hv : IsRibbonElement S r) {χ : A →ₗ[F] F}
    (hχ : IsLeftIntegral χ) (had : IsAdInvariant χ) {κ : Type u} {κ' : Type u'}
    (d : SlicedTangle κ (NoCoupon κ) [] []) (d' : SlicedTangle κ' (NoCoupon κ') [] [])
    (hd : d'.slices.map (·.forgetDirections) = d.slices.map (·.forgetDirections)) :
    adInvariantEvaluation hv χ had d' = adInvariantEvaluation hv χ had d :=
  adInvariantEvaluation_eq_of_forgetDirections hv had
    (circleFunctional_antipode_of hv had (hv.apply_antipode hχ had)) d d' hd

end Canon
