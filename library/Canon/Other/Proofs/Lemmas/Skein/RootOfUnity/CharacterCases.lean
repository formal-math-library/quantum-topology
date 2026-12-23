import Canon.Other.Proofs.CharacterVariety.Basic
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.RegularPoint

/-!
# The three kinds of characters

A character of a group in `SL₂(ℂ)` is that of an irreducible representation, or `h + h⁻¹` for a
homomorphism `h` to `ℂˣ` with a value other than `1` and `-1`, or central: twice a homomorphism to
`{1, -1}`.
-/

noncomputable section

open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {G : Type*} [Group G]

/-- The function `h + h⁻¹` of a homomorphism to `ℂˣ` is a character: that of a diagonal
representation. -/
theorem add_inv_mem_characterVariety (h : G →* ℂˣ) :
    (fun g => (h g : ℂ) + (h g : ℂ)⁻¹) ∈ characterVariety G := by
  refine ⟨{ toFun := fun g => ⟨!![(h g : ℂ), 0; 0, ((h g)⁻¹ : ℂˣ)], by
              simp [Matrix.det_fin_two]⟩
            map_one' := Subtype.ext (by simp [Matrix.one_fin_two])
            map_mul' := fun g k => Subtype.ext (by
              show !![(h (g * k) : ℂ), 0; 0, ((h (g * k))⁻¹ : ℂˣ)] =
                !![(h g : ℂ), 0; 0, ((h g)⁻¹ : ℂˣ)] * !![(h k : ℂ), 0; 0, ((h k)⁻¹ : ℂˣ)]
              simp [mul_comm]) }, funext fun g => ?_⟩
  show (!![(h g : ℂ), 0; 0, ((h g)⁻¹ : ℂˣ)]).trace = _
  simp [Matrix.trace_fin_two]

/-- To prove a property of all characters it suffices to prove it of irreducible, of non-central
abelian and of central ones. -/
theorem characterVariety_subset_of_cases {S : Set (G → ℂ)}
    (hirr : ∀ ρ : G →* SL(2, ℂ), IsIrreducible ρ → character ρ ∈ S)
    (hab : ∀ h : G →* ℂˣ, (∃ g, h g ≠ 1 ∧ h g ≠ -1) →
      (fun g => (h g : ℂ) + (h g : ℂ)⁻¹) ∈ S)
    (hcen : ∀ h : G →* ℂˣ, (∀ g, h g = 1 ∨ h g = -1) → (fun g => 2 * (h g : ℂ)) ∈ S) :
    characterVariety G ⊆ S := by
  rintro _ ⟨ρ, rfl⟩
  by_cases hρ : IsReducible ρ
  · obtain ⟨h, hh⟩ := hρ.exists_character_eq
    rw [show character ρ = fun g => (h g : ℂ) + (h g : ℂ)⁻¹ from funext hh]
    by_cases hc : ∃ g, h g ≠ 1 ∧ h g ≠ -1
    · exact hab h hc
    · push Not at hc
      have hc' : ∀ g, h g = 1 ∨ h g = -1 := fun g => or_iff_not_imp_left.2 (hc g)
      rw [show (fun g => (h g : ℂ) + (h g : ℂ)⁻¹) = fun g => 2 * (h g : ℂ) from funext fun g => by
        rcases hc' g with e | e <;> simp [e] <;> norm_num]
      exact hcen h hc'
  · exact hirr ρ hρ

end Canon.CharacterVariety
