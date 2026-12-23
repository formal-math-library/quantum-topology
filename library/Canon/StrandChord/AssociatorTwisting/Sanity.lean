import Canon.StrandChord.AssociatorTwisting
import Canon.StrandChord.Associator.Sanity

/-!
# Tests for the twisting of an associator

The twisting is the twist `StrandChord.twist` of the theory of associators. Twisting by the unit
changes nothing, twisting by a product is twisting twice, and twisting by the inverse undoes a
twisting; the term of degree zero stays the unit. The twisting by `R = exp(u / 2)` changes no
element. The twisting by the exponential of half a chord on the first strand, an element that
is neither symmetric nor trivial on deleting a strand, multiplies every element on the right by
`exp(θ₁ / 2) * R₁₂ ^ 2`; the factor cannot be moved to the left, so the order of the five
factors matters. The twisting of an associator by an invertible symmetric element that becomes
`1` when either strand is deleted is again an associator, and any two associators are twistings
of each other by such an element.
-/

namespace StrandChord

namespace AssociatorTwistingSanity

open CompletedChordAlgebra Diagram

section General

variable (R : Type*) [CommRing R]

/-- Link. The twisting is the twist of `StrandChord.twist`. -/
theorem associatorTwisting_eq_twist (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3)) : associatorTwisting R F Φ = twist R F Φ :=
  rfl

/-- Value. Twisting by the unit changes nothing. -/
theorem associatorTwisting_one (Φ : CompletedChordAlgebra R (Fin 3)) :
    associatorTwisting R 1 Φ = Φ :=
  twist_one_eq_self R Φ

/-- Property. Twisting by a product is twisting by the first factor and then by the second. -/
theorem associatorTwisting_mul (F G : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    associatorTwisting R (F * G) Φ = associatorTwisting R G (associatorTwisting R F Φ) :=
  twist_mul_eq_twist_twist R F G Φ

/-- Property. Twisting by the inverse undoes the twisting. -/
theorem associatorTwisting_inv_associatorTwisting (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3)) :
    associatorTwisting R F⁻¹ (associatorTwisting R F Φ) = Φ :=
  twist_inv_twist R F Φ

/-- Property. If `F` and `Φ` start with the unit then so does the twisting of `Φ` by `F`. -/
theorem component_zero_associatorTwisting (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3))
    (hF : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 2)) 0 F.val = 1)
    (hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0
      (associatorTwisting R F Φ) = 1 :=
  component_zero_twist R F Φ hF hΦ

end General

section Values

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Value. Twisting by `R = exp(u / 2)`, for the diagram `u` on two strands with one chord,
changes no element. -/
theorem associatorTwisting_rMatrix (Φ : CompletedChordAlgebra R (Fin 3)) :
    associatorTwisting R (rMatrix R (0 : Fin 2) 1) Φ = Φ :=
  twist_rMatrix_eq_self R Φ

/-- Value. Over the rational numbers, twisting the unit by `R = exp(u / 2)` gives the unit. -/
theorem associatorTwisting_rMatrix_one_rat :
    associatorTwisting ℚ (rMatrix ℚ (0 : Fin 2) 1) 1 = 1 :=
  twist_rMatrix_one_rat

/-- Value. Let `θ` be the diagram on two strands whose chord has both end points on the first
strand. Twisting any `Φ` by `exp(θ / 2)` multiplies it on the right by
`exp(θ₁ / 2) * R₁₂ ^ 2`. -/
theorem associatorTwisting_rMatrix_zero_zero (Φ : CompletedChordAlgebra R (Fin 3)) :
    associatorTwisting R (rMatrix R (0 : Fin 2) 0) Φ =
      Φ * ((rMatrix R (0 : Fin 3) 0).val * (rMatrix R (0 : Fin 3) 1).val ^ 2) :=
  twist_rMatrix_zero_zero R Φ

/-- Counterexample. The factor of the preceding value cannot be moved to the left of `Φ`: for
`Φ` the chord joining the first and the last strand the two products differ. So the value
depends on the order of the five factors of the twisting. -/
theorem associatorTwisting_rMatrix_zero_zero_chord_ne :
    associatorTwisting ℚ (rMatrix ℚ (0 : Fin 2) 0) (ofDiagram ℚ (chord (0 : Fin 3) 2)) ≠
      (rMatrix ℚ (0 : Fin 3) 0).val * (rMatrix ℚ (0 : Fin 3) 1).val ^ 2 *
        ofDiagram ℚ (chord (0 : Fin 3) 2) :=
  twist_rMatrix_zero_zero_chord_ne

/-- Property. The twisting of an associator by an invertible symmetric element that becomes `1`
when either of its strands is deleted is again an associator. -/
theorem isAssociator_associatorTwisting {Φ : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsAssociator R Φ) (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) (h0 : delete R 0 F.val = 1)
    (h1 : delete R 1 F.val = 1) : IsAssociator R (associatorTwisting R F Φ) :=
  isAssociator_twist_of_symmetric R hΦ F hsym h0 h1

/-- Property. Any two associators are twistings of each other by an invertible symmetric
element that becomes `1` when either of its strands is deleted. -/
theorem exists_associatorTwisting_eq {Φ Φ' : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ') :
    ∃ F : (CompletedChordAlgebra R (Fin 2))ˣ, permute R (Equiv.swap 0 1) F.val = F.val ∧
      delete R 0 F.val = 1 ∧ delete R 1 F.val = 1 ∧ Φ' = associatorTwisting R F Φ :=
  exists_twist_eq_of_isAssociator R hΦ hΦ'

/-- Example. Over the complex numbers, the setting of the source: every twisting of the
Knizhnik–Zamolodchikov associator `Φ_KZ = φ(u₁₂ / (2 π i), u₂₃ / (2 π i))` by an invertible
symmetric element that becomes `1` when either strand is deleted is an associator. -/
theorem isAssociator_associatorTwisting_kz (F : (CompletedChordAlgebra ℂ (Fin 2))ˣ)
    (hsym : permute ℂ (Equiv.swap 0 1) F.val = F.val) (h0 : delete ℂ 0 F.val = 1)
    (h1 : delete ℂ 1 F.val = 1) :
    IsAssociator ℂ (associatorTwisting ℂ F
      (evalChords ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ KZ.phi)) :=
  isAssociator_associatorTwisting ℂ isAssociator_evalChords_kz F hsym h0 h1

/-- Example. Every associator with complex coefficients is a twisting of the
Knizhnik–Zamolodchikov associator. -/
theorem exists_associatorTwisting_kz_eq {Φ : CompletedChordAlgebra ℂ (Fin 3)}
    (hΦ : IsAssociator ℂ Φ) :
    ∃ F : (CompletedChordAlgebra ℂ (Fin 2))ˣ, permute ℂ (Equiv.swap 0 1) F.val = F.val ∧
      delete ℂ 0 F.val = 1 ∧ delete ℂ 1 F.val = 1 ∧
      Φ = associatorTwisting ℂ F (evalChords ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ KZ.phi) :=
  exists_associatorTwisting_eq ℂ isAssociator_evalChords_kz hΦ

end Values

end AssociatorTwistingSanity

end StrandChord
