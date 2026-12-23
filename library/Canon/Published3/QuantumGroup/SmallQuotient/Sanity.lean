/-
Tests of the projection onto the small quantum group.
-/
import Canon.Published3.QuantumGroup.SmallQuotient
import Canon.QuantumGroup.QuantumSlTwo.Hopf

/-!
# The projection onto the small quantum group, tested

The projection keeps the generators, is surjective and respects comultiplication and counit.
Homomorphisms that satisfy the three further relations factor through it in exactly one way.  It is
not injective.
-/

namespace Published3.SmallQuotientSanity

open QuantumGroup TensorProduct

universe u v

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ) [NeZero ℓ]

/-- The generators are kept. -/
theorem smallQuotient_generators :
    smallQuotient ζ ℓ (QuantumSlTwo.E ζ) = SmallSlTwo.E ζ ℓ ∧
      smallQuotient ζ ℓ (QuantumSlTwo.F ζ) = SmallSlTwo.F ζ ℓ ∧
      smallQuotient ζ ℓ (QuantumSlTwo.K ζ) = SmallSlTwo.K ζ ℓ := by
  simp [smallQuotient]

/-- The inverse of `K` goes to the inverse of `K`. -/
theorem smallQuotient_Kinv_mul :
    smallQuotient ζ ℓ (QuantumSlTwo.Kinv ζ) * SmallSlTwo.K ζ ℓ = 1 := by
  rw [← (smallQuotient_generators ζ ℓ).2.2, ← map_mul, QuantumSlTwo.Kinv_mul_K, map_one]

/-- The elements `E ^ ℓ`, `F ^ ℓ` and `K ^ ℓ - 1` go to zero. -/
theorem smallQuotient_pow :
    smallQuotient ζ ℓ (QuantumSlTwo.E ζ ^ ℓ) = 0 ∧ smallQuotient ζ ℓ (QuantumSlTwo.F ζ ^ ℓ) = 0 ∧
      smallQuotient ζ ℓ (QuantumSlTwo.K ζ ^ ℓ) = 1 := by
  obtain ⟨hE, hF, hK⟩ := smallQuotient_generators ζ ℓ
  simp only [map_pow, hE, hF, hK, SmallSlTwo.E_pow, SmallSlTwo.F_pow, SmallSlTwo.K_pow, and_self]

/-- A homomorphism from the quantum group in whose image the three further relations hold factors
through the small quantum group, in exactly one way. -/
theorem existsUnique_comp_smallQuotient {A : Type v} [Ring A] [Algebra k A]
    (φ : QuantumSlTwo ζ →ₐ[k] A) (hE : φ (QuantumSlTwo.E ζ) ^ ℓ = 0)
    (hF : φ (QuantumSlTwo.F ζ) ^ ℓ = 0) (hK : φ (QuantumSlTwo.K ζ) ^ ℓ = 1) :
    ∃! ψ : SmallSlTwo ζ ℓ →ₐ[k] A, ψ.comp (smallQuotient ζ ℓ) = φ := by
  obtain ⟨gE, gF, gK⟩ := smallQuotient_generators ζ ℓ
  have hKinv : φ (QuantumSlTwo.Kinv ζ) = φ (QuantumSlTwo.K ζ) ^ (ℓ - 1) := by
    have h1 : φ (QuantumSlTwo.Kinv ζ) * φ (QuantumSlTwo.K ζ) = 1 := by
      rw [← map_mul, QuantumSlTwo.Kinv_mul_K, map_one]
    calc φ (QuantumSlTwo.Kinv ζ)
        = φ (QuantumSlTwo.Kinv ζ) * (φ (QuantumSlTwo.K ζ) * φ (QuantumSlTwo.K ζ) ^ (ℓ - 1)) := by
          rw [mul_pow_sub_one (NeZero.ne ℓ), hK, mul_one]
      _ = φ (QuantumSlTwo.K ζ) ^ (ℓ - 1) := by rw [← mul_assoc, h1, one_mul]
  refine ⟨SmallSlTwo.lift (φ (QuantumSlTwo.E ζ)) (φ (QuantumSlTwo.F ζ)) (φ (QuantumSlTwo.K ζ))
    hK hE hF ?_ ?_ ?_, ?_, fun ψ hψ => ?_⟩
  · rw [← map_mul, QuantumSlTwo.K_mul_E, map_smul, map_mul]
  · rw [← map_mul, QuantumSlTwo.K_mul_F, map_smul, map_mul, zpow_neg, zpow_ofNat]
  · rw [← map_mul, ← map_mul, ← map_sub, QuantumSlTwo.E_mul_F_sub_F_mul_E, map_smul, map_sub, hKinv]
  · exact QuantumSlTwo.algHom_ext (by simp [gE]) (by simp [gF]) (by simp [gK])
  · refine SmallSlTwo.algHom_ext ζ ℓ ?_ ?_ ?_
    · simp [← hψ, gE]
    · simp [← hψ, gF]
    · simp [← hψ, gK]

/-- The projection is surjective. -/
theorem smallQuotient_surjective : Function.Surjective (smallQuotient ζ ℓ) := by
  intro x
  obtain ⟨x, rfl⟩ : ∃ y, SmallSlTwo.mk ζ ℓ y = x := RingQuot.mkAlgHom_surjective k _ x
  obtain ⟨gE, gF, gK⟩ := smallQuotient_generators ζ ℓ
  refine ⟨FreeAlgebra.lift k ![QuantumSlTwo.E ζ, QuantumSlTwo.F ζ, QuantumSlTwo.K ζ] x, ?_⟩
  have h : (smallQuotient ζ ℓ).comp
      (FreeAlgebra.lift k ![QuantumSlTwo.E ζ, QuantumSlTwo.F ζ, QuantumSlTwo.K ζ]) =
        SmallSlTwo.mk ζ ℓ := by
    ext i
    fin_cases i
    · simp [gE, SmallSlTwo.E]
    · simp [gF, SmallSlTwo.F]
    · simp [gK, SmallSlTwo.K]
  exact congrArg (fun f : FreeAlgebra k (Fin 3) →ₐ[k] SmallSlTwo ζ ℓ => f x) h

/-- For `ℓ` odd and a field in which `2 ≠ 0` the projection is not injective: `K ^ ℓ` and `1` have
the same image and are different. -/
theorem smallQuotient_not_injective (hℓ : Odd ℓ) (h2 : (2 : k) ≠ 0) :
    ¬ Function.Injective (smallQuotient ζ ℓ) := by
  intro h
  have h1 : QuantumSlTwo.K ζ ^ ℓ = 1 := h ((smallQuotient_pow ζ ℓ).2.2.trans (map_one _).symm)
  have h3 := congrArg (QuantumSlTwo.lift ζ (0 : k) 0 (-1) (-1) (by simp) (by simp) (by simp)
    (by simp) (by simp)) h1
  rw [map_pow, QuantumSlTwo.lift_K, map_one, hℓ.neg_one_pow] at h3
  exact h2 (by linear_combination -h3)

section Hopf

variable [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

/-- The projection respects the comultiplications. -/
theorem comul_smallQuotient (x : QuantumSlTwo ζ) :
    CoalgebraStruct.comul (R := k) (smallQuotient ζ ℓ x) =
      Algebra.TensorProduct.map (smallQuotient ζ ℓ) (smallQuotient ζ ℓ)
        (CoalgebraStruct.comul (R := k) x) := by
  obtain ⟨gE, gF, gK⟩ := smallQuotient_generators ζ ℓ
  have gK' : smallQuotient ζ ℓ (QuantumSlTwo.Kinv ζ) = SmallSlTwo.K ζ ℓ ^ (ℓ - 1) := by
    simp [smallQuotient]
  have h : (SmallSlTwo.comulAlgHom ζ ℓ).comp (smallQuotient ζ ℓ) =
      (Algebra.TensorProduct.map (smallQuotient ζ ℓ) (smallQuotient ζ ℓ)).comp
        (QuantumSlTwo.comulAlgHom ζ) :=
    QuantumSlTwo.algHom_ext
      (by simp [gE, gK, SmallSlTwo.comulAlgHom, add_comm])
      (by simp [gF, gK', SmallSlTwo.comulAlgHom, add_comm])
      (by simp [gK, SmallSlTwo.comulAlgHom])
  exact congrArg (fun f : QuantumSlTwo ζ →ₐ[k] SmallSlTwo ζ ℓ ⊗[k] SmallSlTwo ζ ℓ => f x) h

/-- The projection respects the counits. -/
theorem counit_smallQuotient (x : QuantumSlTwo ζ) :
    CoalgebraStruct.counit (R := k) (smallQuotient ζ ℓ x) = CoalgebraStruct.counit (R := k) x := by
  obtain ⟨gE, gF, gK⟩ := smallQuotient_generators ζ ℓ
  have h : (SmallSlTwo.counitAlgHom ζ ℓ).comp (smallQuotient ζ ℓ) = QuantumSlTwo.counitAlgHom ζ :=
    QuantumSlTwo.algHom_ext (by simp [gE, SmallSlTwo.counitAlgHom])
      (by simp [gF, SmallSlTwo.counitAlgHom]) (by simp [gK, SmallSlTwo.counitAlgHom])
  exact congrArg (fun f : QuantumSlTwo ζ →ₐ[k] k => f x) h

end Hopf

end Published3.SmallQuotientSanity
