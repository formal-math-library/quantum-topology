import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Published3.CharacterVariety.CharacterComorphism

/-!
# Tests for `Canon.Published3.CharacterVariety.CharacterComorphism`

* The value of the image of a regular function at a representation; the image of a trace function is
  the sum of the diagonal entries.
* The comorphism is injective, since every character comes from a representation, and conjugation
  does not change the functions in its image. For `n = 2` these are all functions that conjugation
  does not change.
* For the infinite cyclic group and `n = 2` the upper left entry of the generator is not in the
  image.
-/

namespace Published3.CharacterComorphismSanity

open CharacterVariety Matrix

variable (n : ℕ) (G : Type*) [Group G]

/-- The value at a representation is the value of the given function at its character. -/
theorem characterComorphism_apply (f : characterCoordinateRingSL n G)
    (ρ : G →* SpecialLinearGroup (Fin n) ℂ) :
    (characterComorphism n G f).1 ρ = f.1 (characterMapSL ρ) :=
  rfl

/-- The image of the trace function of an element is the sum of its diagonal entries. -/
theorem characterComorphism_traceFunction (g : G)
    (h : traceFunctionSL g ∈ characterCoordinateRingSL n G)
    (ρ : G →* SpecialLinearGroup (Fin n) ℂ) :
    (characterComorphism n G ⟨traceFunctionSL g, h⟩).1 ρ = ∑ i, (ρ g).1 i i :=
  rfl

/-- The comorphism is injective. -/
theorem characterComorphism_injective : Function.Injective (characterComorphism n G) := by
  refine fun f f' h => Subtype.ext (funext ?_)
  rintro ⟨_, ρ, rfl⟩
  exact congrArg (fun F => F.1 ρ) h

/-- Conjugation does not change the functions in the image. -/
theorem characterComorphism_conj (f : characterCoordinateRingSL n G)
    (A : SpecialLinearGroup (Fin n) ℂ) (ρ : G →* SpecialLinearGroup (Fin n) ℂ) :
    (characterComorphism n G f).1 ((MulAut.conj A).toMonoidHom.comp ρ) =
      (characterComorphism n G f).1 ρ := by
  refine congrArg f.1 (Subtype.ext (funext fun g => ?_))
  change Matrix.trace (A.1 * (ρ g).1 * (A⁻¹).1) = Matrix.trace (ρ g).1
  rw [trace_mul_cycle, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
    one_mul]

/-- For `n = 2` the image of the comorphism consists of the regular functions that are invariant
under conjugation. -/
theorem mem_range_characterComorphism_iff (f : coordinateRingSL 2 G) :
    f ∈ (characterComorphism 2 G).range ↔ ∀ A ρ, f.1 (conjRep A ρ) = f.1 ρ := by
  constructor
  · rintro ⟨F, rfl⟩ A ρ
    exact (characterCoordinateRingEquivInvariantRing F).2.2 A ρ
  · intro h
    obtain ⟨F, hF⟩ := characterCoordinateRingEquivInvariantRing.surjective ⟨f.1, f.2, h⟩
    have h' := congrArg Subtype.val hF
    exact ⟨F, Subtype.ext h'⟩

/-- For the infinite cyclic group the upper left entry of the generator is not in the image. -/
theorem entry_notMem_range (f : coordinateRingSL 2 (Multiplicative ℤ))
    (hf : ∀ ρ, f.1 ρ = (ρ (.ofAdd 1)).1 0 0) :
    f ∉ (characterComorphism 2 (Multiplicative ℤ)).range := by
  intro h
  let D : SpecialLinearGroup (Fin 2) ℂ := ⟨!![2, 0; 0, 2⁻¹], by simp⟩
  let A : SpecialLinearGroup (Fin 2) ℂ := ⟨!![0, 1; -1, 0], by simp⟩
  have h1 := (mem_range_characterComorphism_iff _ f).1 h A (zpowersHom _ D)
  have h2 : zpowersHom _ D (.ofAdd 1) = D := zpow_one D
  have h3 : conjRep A (zpowersHom _ D) (.ofAdd 1) = A * D * A⁻¹ := congrArg (A * · * A⁻¹) h2
  rw [hf, hf, h2, h3] at h1
  have h4 : (!![0, 1; -1, 0] * !![2, 0; 0, 2⁻¹] * (!![0, 1; -1, 0]).adjugate :
    Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (!![2, 0; 0, 2⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := h1
  norm_num [adjugate_fin_two] at h4

end Published3.CharacterComorphismSanity
