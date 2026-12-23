/-
Tests for associators of chord diagrams in the form of Drinfeld.
-/
import Canon.StrandChord.ChordAssociator
import Canon.StrandChord.Associator.Sanity

/-!
# Tests for Drinfeld associators of chord diagrams

* The four conditions, written out: strong invertibility at the three strands, skew symmetry,
  the pentagon and the hexagon relation.
* Elements that are not associators: zero, the unit (which satisfies all conditions but the
  hexagon relation) and the invertible element `R ⊗ id`.
* The example of the source: the Knizhnik–Zamolodchikov associator; there is also an associator
  with rational coefficients.
* First consequences: the term of degree zero is the unit, an associator is invertible with
  inverse `Φ^{321}`, the hexagon relation with the inverses of `R`, `R₁₃`, `R₁₂` holds, twists by
  symmetric elements are associators and any two associators are related by such a twist.
-/

namespace StrandChord.ChordAssociatorSanity

open StrandChord CompletedChordAlgebra

section General

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Property. An associator is an element that satisfies the four conditions: deleting any one
of the three strands gives the unit, `Φ^{321}` is a two-sided inverse, the pentagon relation and
the hexagon relation. -/
theorem isChordAssociator_iff (Φ : CompletedChordAlgebra R (Fin 3)) :
    IsChordAssociator R Φ ↔
      (∀ i : Fin 3, delete R i Φ = 1) ∧
      (Φ * permute R (Equiv.swap 0 2) Φ = 1 ∧ permute R (Equiv.swap 0 2) Φ * Φ = 1) ∧
      addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ ∧
      permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ =
        (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ *
          (rMatrix R (0 : Fin 3) 1).val := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ⟨h.mul_permute, h.permute_mul⟩, h.pentagon, h.hexagon⟩
    fin_cases i
    · exact h.delete_zero
    · exact h.delete_one
    · exact h.delete_two
  · rintro ⟨h1, ⟨h2, h3⟩, h4, h5⟩
    exact ⟨h1 0, h1 1, h1 2, h2, h3, h4, h5⟩

/-- Property. The condition is that of `StrandChord.IsAssociator`. -/
theorem isChordAssociator_iff_isAssociator (Φ : CompletedChordAlgebra R (Fin 3)) :
    IsChordAssociator R Φ ↔ IsAssociator R Φ :=
  Iff.rfl

/-- Value. The term of degree zero of an associator is the unit. -/
theorem component_zero_of_isChordAssociator {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsChordAssociator R Φ) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1 :=
  component_zero_of_isAssociator R h

/-- Property. An associator is invertible, and its inverse is its image under the exchange of
the first and the last strand. -/
theorem isUnit_and_inv_of_isChordAssociator {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsChordAssociator R Φ) :
    IsUnit Φ ∧ ∀ Ψ : CompletedChordAlgebra R (Fin 3), Φ * Ψ = 1 →
      Ψ = permute R (Equiv.swap 0 2) Φ :=
  isUnit_and_inv_of_isAssociator R h

/-- Property. The hexagon relation in which `R`, `R₁₃` and `R₁₂` are replaced by their inverses
follows from the conditions. -/
theorem hexagon_inv_of_isChordAssociator {Φ : CompletedChordAlgebra R (Fin 3)}
    (h : IsChordAssociator R Φ) :
    permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1)⁻¹.val * Φ =
      (rMatrix R (0 : Fin 3) 2)⁻¹.val * permute R (Equiv.swap 0 1) Φ *
        (rMatrix R (0 : Fin 3) 1)⁻¹.val :=
  hexagon_inv_of_isAssociator R h

/-- Property. The twist of an associator by an invertible symmetric element that becomes `1`
when either strand is deleted is an associator. -/
theorem isChordAssociator_twist_of_symmetric {Φ : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsChordAssociator R Φ) (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) (h0 : delete R 0 F.val = 1)
    (h1 : delete R 1 F.val = 1) : IsChordAssociator R (twist R F Φ) :=
  isAssociator_twist_of_symmetric R hΦ F hsym h0 h1

/-- Property. Any two associators are related by the twist by an invertible symmetric element
that becomes `1` when either strand is deleted. -/
theorem exists_twist_eq_of_isChordAssociator {Φ Φ' : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsChordAssociator R Φ) (hΦ' : IsChordAssociator R Φ') :
    ∃ F : (CompletedChordAlgebra R (Fin 2))ˣ, permute R (Equiv.swap 0 1) F.val = F.val ∧
      delete R 0 F.val = 1 ∧ delete R 1 F.val = 1 ∧ Φ' = twist R F Φ :=
  exists_twist_eq_of_isAssociator R hΦ hΦ'

end General

/-- Non-example. Zero is not an associator. -/
theorem not_isChordAssociator_zero :
    ¬ IsChordAssociator ℚ (0 : CompletedChordAlgebra ℚ (Fin 3)) :=
  not_isAssociator_zero

/-- Non-example. The unit is not an associator: it satisfies strong invertibility, skew symmetry
and the pentagon relation, but the hexagon relation would make the chords `u₁₂` and `u₁₃`
commute. -/
theorem not_isChordAssociator_one :
    ¬ IsChordAssociator ℚ (1 : CompletedChordAlgebra ℚ (Fin 3)) :=
  not_isAssociator_one

/-- Non-example. The element `R ⊗ id = exp (u₁₂ / 2)` on three strands is invertible but not an
associator: deleting the last strand gives `R`, which is not the unit. -/
theorem not_isChordAssociator_addStrand_rMatrix :
    ¬ IsChordAssociator ℚ (addStrand ℚ 2 (rMatrix ℚ (0 : Fin 2) 1).val) :=
  not_isAssociator_addStrand_rMatrix

/-- Example. The Knizhnik–Zamolodchikov associator
`Φ_KZ = φ (u₁₂ / (2 π i), u₂₃ / (2 π i))`, the value of the series `KZ.phi` at the chords divided
by `2 π i`, is an associator. -/
theorem isChordAssociator_evalChords_kz :
    IsChordAssociator ℂ (evalChords ℂ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ KZ.phi) :=
  isAssociator_evalChords_kz

/-- Example. There is an associator with rational coefficients. -/
theorem exists_isChordAssociator_and_isRational :
    ∃ Φ : CompletedChordAlgebra ℂ (Fin 3), IsChordAssociator ℂ Φ ∧ IsRational ℂ Φ :=
  exists_isAssociator_and_isRational

end StrandChord.ChordAssociatorSanity
