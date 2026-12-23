/-
Tests of the Hopf algebra structure of the quantum group of `sl₂`.
-/
import Canon.QuantumGroup.QuantumSlTwo.Hopf
import Canon.QuantumGroup.QuantumSlTwo.Sanity
import Canon.QuantumGroup.UnrolledHopf
import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfComparison

/-!
# Tests of `QuantumGroup.QuantumSlTwo.instHopfAlgebra`

* The values on the generators; the square of the antipode; the group-like and skew-primitive
  generators.
* The structure is the one carried over from the model without inverses, and the map to the
  unrolled quantum group respects it.
* The coproduct is not symmetric: its two sides are told apart by characters.
-/

namespace QuantumGroup.QuantumSlTwoHopfSanity

noncomputable section

open QuantumSlTwo TensorProduct

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-- The values of the coproduct on the four generators. -/
theorem comul_generators :
    Coalgebra.comul (R := k) (E q) = 1 ⊗ₜ E q + E q ⊗ₜ K q ∧
      Coalgebra.comul (R := k) (F q) = Kinv q ⊗ₜ F q + F q ⊗ₜ 1 ∧
      Coalgebra.comul (R := k) (K q) = K q ⊗ₜ K q ∧
      Coalgebra.comul (R := k) (Kinv q) = Kinv q ⊗ₜ Kinv q :=
  ⟨comul_E q, comul_F q, comul_K q, comul_Kinv q⟩

/-- The values of the counit and of the antipode on the generators. -/
theorem counit_and_antipode_generators :
    (Coalgebra.counit (R := k) (E q) = 0 ∧ Coalgebra.counit (R := k) (F q) = 0 ∧
      Coalgebra.counit (R := k) (K q) = 1) ∧
    (HopfAlgebra.antipode k (E q) = -(E q * Kinv q) ∧
      HopfAlgebra.antipode k (F q) = -(K q * F q) ∧ HopfAlgebra.antipode k (K q) = Kinv q) :=
  ⟨⟨counit_E q, counit_F q, counit_K q⟩, antipode_E q, antipode_F q, antipode_K q⟩

/-- `K` is group-like. -/
theorem isGroupLikeElem_K : IsGroupLikeElem k (K q) :=
  ⟨counit_K q, comul_K q⟩

/-- The square of the antipode multiplies `E` by `q²` and `F` by `q⁻²`. -/
theorem antipode_antipode_E_and_F :
    HopfAlgebra.antipode k (HopfAlgebra.antipode k (E q)) = (q : k) ^ 2 • E q ∧
      HopfAlgebra.antipode k (HopfAlgebra.antipode k (F q)) = (q : k) ^ (-2 : ℤ) • F q := by
  constructor
  · simp [HopfAlgebra.antipode_mul_antidistrib, ← mul_assoc, K_mul_E_mul_Kinv]
  · simp [HopfAlgebra.antipode_mul_antidistrib, K_mul_F_mul_Kinv]

/-- On two characters `φ`, `ψ` the coproduct of `E` takes the value `ψ E + φ E ψ K`. -/
theorem comul_E_eval (φ ψ : QuantumSlTwo q →ₐ[k] k) :
    LinearMap.mul' k k (TensorProduct.map φ.toLinearMap ψ.toLinearMap
      (Coalgebra.comul (R := k) (E q))) = ψ (E q) + φ (E q) * ψ (K q) := by
  simp

/-- A character at `q = 1` with given values `e` of `E` and `κ ≠ 0` of `K`, and `0` of `F`, when
`κ = κ⁻¹`. -/
def signCharacter (e : ℚ) (κ : ℚ) (h : κ * κ = 1) : QuantumSlTwo (1 : ℚˣ) →ₐ[ℚ] ℚ :=
  lift 1 e 0 κ κ h h (by rw [mul_right_comm, h]; simp) (by simp) (by simp)

/-- The coproduct is not cocommutative: at `q = 1` the two orders of the characters
`(E, K) ↦ (1, -1)` and `(E, K) ↦ (1, 1)` give `2` and `0` on `E`. -/
theorem exists_comul_E_asymmetric :
    ∃ φ ψ : QuantumSlTwo (1 : ℚˣ) →ₐ[ℚ] ℚ,
      LinearMap.mul' ℚ ℚ (TensorProduct.map φ.toLinearMap ψ.toLinearMap
        (Coalgebra.comul (R := ℚ) (E 1))) = 2 ∧
      LinearMap.mul' ℚ ℚ (TensorProduct.map ψ.toLinearMap φ.toLinearMap
        (Coalgebra.comul (R := ℚ) (E 1))) = 0 := by
  refine ⟨signCharacter 1 (-1) (by norm_num), signCharacter 1 1 (by norm_num), ?_, ?_⟩ <;>
    · simp [signCharacter]
      try norm_num

/-- The structure is the Hopf algebra structure carried over from the model without inverses. -/
theorem eq_transported (h₁ : q ≠ 1) (h₂ : q ≠ -1) (x : QuantumSlTwo q) :
    Coalgebra.comul (R := k) x =
        (letI := QuantumSlTwoSanity.hopfAlgebra h₁ h₂; Coalgebra.comul (R := k) x) ∧
      Coalgebra.counit (R := k) x =
        (letI := QuantumSlTwoSanity.hopfAlgebra h₁ h₂; Coalgebra.counit (R := k) x) := by
  obtain ⟨hK, hE, hF⟩ := QuantumSlTwoSanity.comul_generators h₁ h₂
  obtain ⟨eK, eE, eF⟩ := QuantumSlTwoSanity.counit_generators h₁ h₂
  constructor
  · refine AlgHom.congr_fun (φ₁ := Bialgebra.comulAlgHom k (QuantumSlTwo q))
      (φ₂ := @Bialgebra.comulAlgHom k (QuantumSlTwo q) _ _
        (QuantumSlTwoSanity.hopfAlgebra h₁ h₂).toBialgebra) (algHom_ext ?_ ?_ ?_) x
    · exact (comul_E q).trans (hE.trans (add_comm _ _)).symm
    · exact (comul_F q).trans (hF.trans (add_comm _ _)).symm
    · exact (comul_K q).trans hK.symm
  · refine AlgHom.congr_fun (φ₁ := Bialgebra.counitAlgHom k (QuantumSlTwo q))
      (φ₂ := @Bialgebra.counitAlgHom k (QuantumSlTwo q) _ _
        (QuantumSlTwoSanity.hopfAlgebra h₁ h₂).toBialgebra) (algHom_ext ?_ ?_ ?_) x
    · exact (counit_E q).trans eE.symm
    · exact (counit_F q).trans eF.symm
    · exact (counit_K q).trans eK.symm

/-- The map to the unrolled quantum group respects the coproduct and the antipode. -/
theorem toUnrolled_respects (x : QuantumSlTwo q) :
    Algebra.TensorProduct.map (SemiRestricted.toUnrolled q) (SemiRestricted.toUnrolled q)
        (Coalgebra.comul (R := k) x) =
      Coalgebra.comul (R := k) (SemiRestricted.toUnrolled q x) ∧
    SemiRestricted.toUnrolled q (HopfAlgebra.antipode k x) =
      HopfAlgebra.antipode k (SemiRestricted.toUnrolled q x) :=
  ⟨AlgHom.congr_fun (SemiRestricted.map_toUnrolled_comp_comul
      (Δ := Bialgebra.comulAlgHom k (QuantumSlTwo q)) (comul_E q) (comul_F q) (comul_K q)) x,
    SemiRestricted.toUnrolled_antipode (by simp)
      (fun a b => by simp [HopfAlgebra.antipode_mul_antidistrib]) (antipode_E q) (antipode_F q)
      (antipode_K q) x⟩

end

end QuantumGroup.QuantumSlTwoHopfSanity
