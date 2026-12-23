/-
Tests of the bar involution of the quantum group of `sl₂` over `ℚ(q)`.
-/
import Canon.QuantumGroup.QuantumSlTwo.BarInvolution
import Canon.QuantumGroup.QuantumSlTwo.Sanity
import Canon.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.StandardRep

/-!
# Tests of `QuantumGroup.QuantumSlTwo.barInvolution`

The values on the generators, antilinearity, the fact that `ψ` is its own inverse and the only
antilinear ring map with these values; its matrix in the basis of ordered monomials
`F^a K^n E^c`; the divided powers and the commutator `E F - F E` as fixed elements; and what `ψ`
is not: it is not linear, it moves `K`, and it is not the identity.
-/

namespace QuantumGroup.QuantumSlTwo.BarInvolutionSanity

open QuantumGroup.QuantumSlTwoSanity

/-! ### Values on the generators -/

/-- `ψ E = E`. -/
theorem barInvolution_E : barInvolution (E (genericParameter ℚ)) = E (genericParameter ℚ) := by
  simp [barInvolution, barHom]

/-- `ψ F = F`. -/
theorem barInvolution_F : barInvolution (F (genericParameter ℚ)) = F (genericParameter ℚ) := by
  simp [barInvolution, barHom]

/-- `ψ K = K⁻¹`. -/
theorem barInvolution_K : barInvolution (K (genericParameter ℚ)) = Kinv (genericParameter ℚ) := by
  simp [barInvolution, barHom]

/-- `ψ K⁻¹ = K`. -/
theorem barInvolution_Kinv :
    barInvolution (Kinv (genericParameter ℚ)) = K (genericParameter ℚ) := by
  simp [barInvolution, barHom]

/-! ### Antilinearity -/

/-- `ψ (f x) = f̄ ψ (x)`: the bar involution is antilinear over `ℚ(q)`. -/
theorem barInvolution_smul (f : RatFunc ℚ) (x : QuantumSlTwo (genericParameter ℚ)) :
    barInvolution (f • x) = ratFuncBar f • barInvolution x :=
  semilinearLift_smul _ _ _ _ _ _ _ _ _ _ _ f x

/-- On the scalars, the bar involution is the bar involution of `ℚ(q)`. -/
theorem barInvolution_algebraMap (f : RatFunc ℚ) :
    barInvolution (algebraMap (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) f) =
      algebraMap (RatFunc ℚ) (QuantumSlTwo (genericParameter ℚ)) (ratFuncBar f) := by
  rw [Algebra.algebraMap_eq_smul_one, barInvolution_smul, map_one,
    Algebra.algebraMap_eq_smul_one]

/-- `ψ (q x) = q⁻¹ ψ (x)`. -/
theorem barInvolution_X_smul (x : QuantumSlTwo (genericParameter ℚ)) :
    barInvolution ((RatFunc.X : RatFunc ℚ) • x) = (RatFunc.X : RatFunc ℚ)⁻¹ • barInvolution x := by
  rw [barInvolution_smul, ratFuncBar_X]

/-- The bar involution is linear over `ℚ`. -/
theorem barInvolution_C_smul (r : ℚ) (x : QuantumSlTwo (genericParameter ℚ)) :
    barInvolution ((RatFunc.C r : RatFunc ℚ) • x) = (RatFunc.C r : RatFunc ℚ) • barInvolution x := by
  rw [barInvolution_smul, ratFuncBar_C]

/-! ### The bar involution is an involution, and the only one with its values -/

/-- `ψ (ψ x) = x`. -/
theorem barInvolution_barInvolution (x : QuantumSlTwo (genericParameter ℚ)) :
    barInvolution (barInvolution x) = x :=
  barHom_barHom x

/-- The bar involution is its own inverse. -/
theorem barInvolution_symm : barInvolution.symm = barInvolution :=
  RingEquiv.ext fun x => by
    rw [RingEquiv.symm_apply_eq, barInvolution_barInvolution]

/-- The bar involution is a bijection. -/
theorem bijective_barInvolution : Function.Bijective barInvolution :=
  barInvolution.bijective

/-- The properties in the definition determine `ψ`: a ring endomorphism of `U` that is
antilinear over `ℚ(q)`, fixes `E` and `F` and sends `K` to `K⁻¹` is the bar involution. -/
theorem eq_barInvolution
    (φ : QuantumSlTwo (genericParameter ℚ) →+* QuantumSlTwo (genericParameter ℚ))
    (hφ : ∀ (f : RatFunc ℚ) (x : QuantumSlTwo (genericParameter ℚ)),
      φ (f • x) = ratFuncBar f • φ x)
    (hE : φ (E (genericParameter ℚ)) = E (genericParameter ℚ))
    (hF : φ (F (genericParameter ℚ)) = F (genericParameter ℚ))
    (hK : φ (K (genericParameter ℚ)) = Kinv (genericParameter ℚ))
    (x : QuantumSlTwo (genericParameter ℚ)) : φ x = barInvolution x := by
  have h : φ = (barInvolution : QuantumSlTwo (genericParameter ℚ) →+* _) :=
    ringHom_ext_of_semilinear hφ (fun f y => barInvolution_smul f y)
      (hE.trans barInvolution_E.symm) (hF.trans barInvolution_F.symm)
      (hK.trans barInvolution_K.symm)
  exact congrArg (fun g : QuantumSlTwo (genericParameter ℚ) →+* _ => g x) h

/-! ### The basis of ordered monomials -/

/-- `ψ (K^n) = K^(-n)` for every integer `n`. -/
theorem barInvolution_Kunit_zpow (n : ℤ) :
    barInvolution ((Kunit (genericParameter ℚ) ^ n : (QuantumSlTwo (genericParameter ℚ))ˣ) :
        QuantumSlTwo (genericParameter ℚ)) =
      ((Kunit (genericParameter ℚ) ^ (-n) : (QuantumSlTwo (genericParameter ℚ))ˣ) :
        QuantumSlTwo (genericParameter ℚ)) := by
  have h : Units.map (barInvolution : QuantumSlTwo (genericParameter ℚ) →* _)
      (Kunit (genericParameter ℚ)) = (Kunit (genericParameter ℚ))⁻¹ :=
    Units.ext barInvolution_K
  have h2 := congrArg (fun u : (QuantumSlTwo (genericParameter ℚ))ˣ =>
    (u : QuantumSlTwo (genericParameter ℚ))) (map_zpow (Units.map
      (barInvolution : QuantumSlTwo (genericParameter ℚ) →* _)) (Kunit (genericParameter ℚ)) n)
  rw [h, inv_zpow'] at h2
  exact h2

/-- In the basis of ordered monomials, `ψ (F^a K^n E^c) = F^a K^(-n) E^c`: the bar involution
permutes the basis, and acts on coordinates by the bar involution of `ℚ(q)`. -/
theorem barInvolution_monomial (a : ℕ) (n : ℤ) (c : ℕ) :
    barInvolution (F (genericParameter ℚ) ^ a *
        ((Kunit (genericParameter ℚ) ^ n : (QuantumSlTwo (genericParameter ℚ))ˣ) :
          QuantumSlTwo (genericParameter ℚ)) * E (genericParameter ℚ) ^ c) =
      F (genericParameter ℚ) ^ a *
        ((Kunit (genericParameter ℚ) ^ (-n) : (QuantumSlTwo (genericParameter ℚ))ˣ) :
          QuantumSlTwo (genericParameter ℚ)) * E (genericParameter ℚ) ^ c := by
  rw [map_mul, map_mul, map_pow, map_pow, barInvolution_E, barInvolution_F,
    barInvolution_Kunit_zpow]

/-! ### Fixed elements -/

/-- The bar involution of `ℚ(q)` fixes the quantum factorials. -/
theorem ratFuncBar_qFactorial (n : ℕ) :
    ratFuncBar (qFactorial (genericParameter ℚ) n) = qFactorial (genericParameter ℚ) n := by
  rw [map_qFactorial]
  have h : Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) (genericParameter ℚ) =
      (genericParameter ℚ)⁻¹ :=
    Units.ext (by simp)
  rw [h, qFactorial_inv]

/-- The bar involution fixes the divided powers `E^(n) = E^n / [n]!`. -/
theorem barInvolution_dividedPower_E (n : ℕ) :
    barInvolution (dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) n) =
      dividedPowerB (genericParameter ℚ) (E (genericParameter ℚ)) n := by
  rw [dividedPowerB, barInvolution_smul, map_pow, barInvolution_E, Ring.inverse_eq_inv',
    map_inv₀, ratFuncBar_qFactorial]

/-- The bar involution fixes the divided powers `F^(n) = F^n / [n]!`. -/
theorem barInvolution_dividedPower_F (n : ℕ) :
    barInvolution (dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) n) =
      dividedPowerB (genericParameter ℚ) (F (genericParameter ℚ)) n := by
  rw [dividedPowerB, barInvolution_smul, map_pow, barInvolution_F, Ring.inverse_eq_inv',
    map_inv₀, ratFuncBar_qFactorial]

/-- The bar involution fixes `(K - K⁻¹) / (q - q⁻¹) = E F - F E`, although it moves `K` and
`q`. -/
theorem barInvolution_commutator :
    barInvolution (((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹)⁻¹ •
        (K (genericParameter ℚ) - Kinv (genericParameter ℚ))) =
      ((RatFunc.X : RatFunc ℚ) - (RatFunc.X : RatFunc ℚ)⁻¹)⁻¹ •
        (K (genericParameter ℚ) - Kinv (genericParameter ℚ)) := by
  have h := E_mul_F_sub_F_mul_E (genericParameter ℚ)
  have hX : ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X := rfl
  rw [hX] at h
  rw [← h, map_sub, map_mul, map_mul, barInvolution_E, barInvolution_F]

/-! ### What the bar involution is not -/

/-- The bar involution moves `K`. -/
theorem barInvolution_K_ne : barInvolution (K (genericParameter ℚ)) ≠ K (genericParameter ℚ) := by
  rw [barInvolution_K]
  exact (K_ne_Kinv genericParameter_rat_ne_one genericParameter_rat_ne_neg_one).symm

/-- The bar involution is not the identity. -/
theorem barInvolution_ne_refl :
    barInvolution ≠ RingEquiv.refl (QuantumSlTwo (genericParameter ℚ)) := fun h =>
  barInvolution_K_ne (by rw [h]; rfl)

/-- The bar involution does not exchange `E` and `F`, as the linear automorphism `ω` with
`ω K = K⁻¹` does. -/
theorem barInvolution_E_ne_F :
    barInvolution (E (genericParameter ℚ)) ≠ F (genericParameter ℚ) := by
  rw [barInvolution_E]
  exact E_ne_F genericParameter_rat_ne_one genericParameter_rat_ne_neg_one

/-- The bar involution is not linear over `ℚ(q)`: it sends `q • 1` to `q⁻¹ • 1`, which is not
`q • 1`. -/
theorem not_linear_barInvolution :
    ¬ ∀ (f : RatFunc ℚ) (x : QuantumSlTwo (genericParameter ℚ)),
      barInvolution (f • x) = f • barInvolution x := by
  intro h
  have h1 := (h RatFunc.X 1).symm.trans (barInvolution_X_smul 1)
  rw [map_one, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one] at h1
  have h2 := algebraMap_injective genericParameter_rat_ne_one genericParameter_rat_ne_neg_one h1
  have h3 : (RatFunc.X : RatFunc ℚ) ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [h2]
    exact inv_mul_cancel₀ RatFunc.X_ne_zero
  exact ratFunc_X_pow_ne_one two_ne_zero h3

end QuantumGroup.QuantumSlTwo.BarInvolutionSanity
