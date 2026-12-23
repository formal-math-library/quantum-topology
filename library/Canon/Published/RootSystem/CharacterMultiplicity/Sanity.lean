/-
Tests for the multiplicities in a virtual character.
-/
import Canon.Published.RootSystem.CharacterMultiplicity
import Canon.Lemmas.RootSystem.AdamsExpansion
import Canon.Lemmas.Verlinde.RankOneCharacter
import Canon.RootSystem.Multiplicity

/-!
# Tests for the multiplicities in a virtual character

In finite type:

* The multiplicities in a virtual character are its coefficients on the basis of the Weyl
  characters of the dominant weights: the virtual character is the sum of the Weyl characters with
  these multiplicities, and no other integers have this property.
* The multiplicity of `χ_κ` in `χ_x` is one for `κ = x` and zero for the other weights.
* The multiplicities in the product `χ_x χ_y` are the tensor product multiplicities of the library.
* Value: for `𝔰𝔩₂` the square of the character of the vector representation contains the characters
  of highest weights `0` and `2` once, and no other.
-/

namespace Published.RootSystem

namespace CharacterMultiplicitySanity

open QuantumGroup QuantumGroup.CartanDatum

section FiniteType

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The multiplicities are additive in the virtual character. -/
theorem characterMultiplicity_add (E F : AddMonoidAlgebra ℤ (I → ℤ)) (κ : I → ℤ) :
    characterMultiplicity C (E + F) κ =
      characterMultiplicity C E κ + characterMultiplicity C F κ := by
  unfold characterMultiplicity
  split_ifs
  · rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  · rfl

/-- The multiplicity of a weight that is not dominant is zero. -/
theorem characterMultiplicity_of_not_isDominant (E : AddMonoidAlgebra ℤ (I → ℤ)) {κ : I → ℤ}
    (hκ : ¬ C.IsDominant κ) : characterMultiplicity C E κ = 0 :=
  if_neg hκ

/-- The multiplicities in a combination of Weyl characters of dominant weights are the
coefficients of the combination. -/
theorem characterMultiplicity_sum (hC : C.IsFiniteType) (c : (I → ℤ) →₀ ℤ)
    (hc : ∀ μ ∈ c.support, C.IsDominant μ) (κ : I → ℤ) :
    characterMultiplicity C (c.sum fun μ a => a • C.weylCharacter μ) κ = c κ := by
  classical
  by_cases hκ : C.IsDominant κ
  · have hpos {μ : I → ℤ} (hμ : C.IsDominant μ) (i : I) : 0 < (μ + C.rho) i := by
      have := hμ i
      simp only [Pi.add_apply, rho]
      omega
    rw [characterMultiplicity, if_pos hκ, Finsupp.sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl fun μ hμ => by
      rw [smul_mul_assoc, mul_comm, hC.weylAlternant_rho_mul_weylCharacter,
        AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        hC.coeff_weylAlternant_of_pos (hpos (hc μ hμ)) (hpos hκ)]]
    simp only [add_left_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 h).symm
  · rw [characterMultiplicity, if_neg hκ]
    exact (Finsupp.notMem_support_iff.1 fun h => hκ (hc κ h)).symm

/-- **Characterisation.** A virtual character is the sum of the Weyl characters of the dominant
weights with its multiplicities, all but finitely many of which vanish. -/
theorem eq_finsum_characterMultiplicity (hC : C.IsFiniteType) {E : AddMonoidAlgebra ℤ (I → ℤ)}
    (hE : ∀ w : C.weylGroup,
      AddMonoidAlgebra.mapDomain (⇑(w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) E = E) :
    (Function.support (characterMultiplicity C E)).Finite ∧
      E = ∑ᶠ κ, characterMultiplicity C E κ • C.weylCharacter κ := by
  obtain ⟨c, hc, rfl⟩ := hC.exists_eq_sum_smul_weylCharacter hE
  have h := characterMultiplicity_sum hC c hc
  refine ⟨c.support.finite_toSet.subset fun κ hκ => ?_, ?_⟩
  · rw [Function.mem_support, h] at hκ
    exact Finsupp.mem_support_iff.2 hκ
  · simp only [h]
    rw [finsum_eq_sum_of_support_subset (s := c.support)]
    · rfl
    · intro κ hκ
      exact Finsupp.mem_support_iff.2 fun h0 => hκ (by simp [h0])

/-- The simple module of highest weight `x` contains itself once and no other simple module. -/
theorem characterMultiplicity_weylCharacter [DecidableEq (I → ℤ)] (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) (κ : I → ℤ) :
    characterMultiplicity C (C.weylCharacter x) κ = if x = κ then 1 else 0 := by
  have h := characterMultiplicity_sum hC (Finsupp.single x 1)
    (fun μ hμ => by rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hμ)]) κ
  rwa [Finsupp.sum_single_index (h := fun μ a => a • C.weylCharacter μ) (zero_smul _ _), one_smul,
    Finsupp.single_apply] at h

/-- **Agreement.** The multiplicities in the product of the characters of two simple modules are the
multiplicities in their tensor product. -/
theorem characterMultiplicity_mul (hC : C.IsFiniteType) {x y : I → ℤ} (hx : C.IsDominant x)
    (hy : C.IsDominant y) (κ : I → ℤ) :
    characterMultiplicity C (C.weylCharacter x * C.weylCharacter y) κ =
      C.tensorMultiplicity x y κ := by
  classical
  have := hC.finite_weylGroup
  have : Fintype C.weylGroup := Fintype.ofFinite _
  by_cases hκ : C.IsDominant κ
  · rw [characterMultiplicity, if_pos hκ, tensorMultiplicity, if_pos ⟨hx, hy, hκ⟩, mul_assoc,
      mul_comm (C.weylCharacter y), hC.weylAlternant_rho_mul_weylCharacter,
      coeff_weylCharacter_mul_weylAlternant, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dotAction]
    congr 2
    abel
  · rw [characterMultiplicity, if_neg hκ, tensorMultiplicity, if_neg fun h => hκ h.2.2]

end FiniteType

section RankOne

/-- **Value.** The square of the character `e^1 + e^(-1)` of the vector representation of `𝔰𝔩₂` is
the sum of the characters of highest weights `0` and `2`. -/
theorem characterMultiplicity_sq (C : CartanDatum (Fin 1)) (n : ℤ) :
    characterMultiplicity C
        ((AddMonoidAlgebra.single ![1] 1 + AddMonoidAlgebra.single ![-1] 1) ^ 2) ![n] =
      if n = 0 ∨ n = 2 then 1 else 0 := by
  have hρ : C.rho = ![1] := by
    ext i
    simp [rho, Subsingleton.elim i 0]
  have hdom : C.IsDominant ![n] ↔ 0 ≤ n := by simp [IsDominant]
  rw [characterMultiplicity, Verlinde.weylAlternant_eq_sub_of_unique, hρ]
  simp only [hdom, sq, add_mul, mul_add, mul_sub, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply]
  simp
  split_ifs <;> omega

end RankOne

end CharacterMultiplicitySanity

end Published.RootSystem
