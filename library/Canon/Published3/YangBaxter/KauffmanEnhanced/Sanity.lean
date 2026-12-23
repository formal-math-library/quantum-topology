import Canon.Lemmas.YangBaxter.Values
import Canon.Published3.YangBaxter.KauffmanEnhanced
import Canon.Published3.YangBaxter.VectorOperator

/-!
# Tests for the enhanced Yang–Baxter operator of a Kauffman braiding

* The circle has the value `s d`, where `d` is the loop value.
* The change of the sign `s` changes the invariant by a sign for each strand and each letter.
* The Kauffman bracket gives the Jones polynomial: for the bracket of a plane and `s = -1` the
  scalar is `a = q ^ 3`, and the circle has the value `q ^ 2 + q ^ (-2)`.
-/

namespace Published3.KauffmanBraiding.EnhancedSanity

open TensorProduct

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {q r : ℂˣ}

/-- The automorphism `μ` exchanges the arguments of the cap, up to the sign. -/
theorem cap_μ (D : KauffmanBraiding ℂ V q r) (s : ℤˣ) (v w : V) :
    D.cap (w ⊗ₜ (D.enhanced s).μ v) = ((s : ℤ) : ℂ) * D.cap (v ⊗ₜ w) := by
  change D.cap (w ⊗ₜ (((s : ℤ) : ℂ) • D.charge v)) = _
  rw [tmul_smul, map_smul, D.cap_charge, smul_eq_mul]

/-- The value of the closure of the trivial braid on `n` strands is the `n`-th power of the signed
loop value. -/
theorem invariant_one (D : KauffmanBraiding ℂ V q r) (s : ℤˣ) (n : ℕ) :
    (D.enhanced s).invariant (1 : Braid.BraidGroup n) = (((s : ℤ) : ℂ) * D.cap D.cup) ^ n := by
  rw [YangBaxter.EnhancedYangBaxterOperator.invariant_one]
  change ((1 : ℂ)⁻¹ * LinearMap.trace ℂ V (((s : ℤ) : ℂ) • D.charge.toLinearMap)) ^ n = _
  rw [map_smul, D.trace_charge, inv_one, one_mul, smul_eq_mul]

/-- The two signs give invariants that differ by a sign for each strand and each letter. -/
theorem invariant_neg (D : KauffmanBraiding ℂ V q r) (s : ℤˣ) {n : ℕ} (β : Braid.BraidGroup n) :
    (D.enhanced (-s)).invariant β =
      (-1) ^ (n + Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β)) *
        (D.enhanced s).invariant β := by
  have h1 : (((D.enhanced (-s)).a : ℂˣ) : ℂ) = -1 * ((D.enhanced s).a : ℂ) := by
    change ((((-s : ℤˣ) : ℤ) : ℂ)) * (r : ℂ) = -1 * (((s : ℤ) : ℂ) * r)
    rw [Units.val_neg, Int.cast_neg]
    ring
  have h2 : (D.enhanced (-s)).μ.toLinearMap = (-1 : ℂ) • (D.enhanced s).μ.toLinearMap := by
    change (((-s : ℤˣ) : ℤ) : ℂ) • D.charge.toLinearMap =
      (-1 : ℂ) • ((s : ℤ) : ℂ) • D.charge.toLinearMap
    rw [Units.val_neg, Int.cast_neg, smul_smul, neg_one_mul]
  have h3 : (PiTensorProduct.map fun _ : Fin n => (D.enhanced (-s)).μ.toLinearMap) =
      (-1 : ℂ) ^ n • PiTensorProduct.map fun _ : Fin n => (D.enhanced s).μ.toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, h2,
      LinearMap.smul_apply]
    rw [MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold YangBaxter.EnhancedYangBaxterOperator.invariant
  rw [h1, h3, LinearMap.comp_smul, map_smul, mul_zpow, zpow_neg (-1 : ℂ), ← inv_zpow,
    zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast]
  have h4 : ((-1 : ℂ))⁻¹ = -1 := by norm_num
  rw [h4, smul_eq_mul]
  change _ * (1 : ℂ) ^ (-(n : ℤ)) * (_ * LinearMap.trace ℂ (⨂[ℂ]^n V)
      ((((D.enhanced s).braidRep n β : LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^n V)) :
        Module.End ℂ (⨂[ℂ]^n V)) ∘ₗ _)) = _ * (_ * (1 : ℂ) ^ (-(n : ℤ)) * _)
  ring

/-- The operator of the Kauffman bracket for `q = 2`. -/
theorem exists_bracket : ∃ D : KauffmanBraiding ℂ (Fin 2 → ℂ) (Units.mk0 2 two_ne_zero)
    (Units.mk0 (-8) (by norm_num)), ((D.enhanced (-1)).a : ℂ) = 8 ∧
      (D.enhanced (-1)).invariant (1 : Braid.BraidGroup 1) = 17 / 4 := by
  have h : ∀ r : ℂˣ, vectorTwist (-1) 2 (Units.mk0 (2 : ℂ) two_ne_zero) = r → (r : ℂ) = -8 →
      ∃ D : KauffmanBraiding ℂ (Fin 2 → ℂ) (Units.mk0 2 two_ne_zero) r,
        ((D.enhanced (-1)).a : ℂ) = 8 ∧
          (D.enhanced (-1)).invariant (1 : Braid.BraidGroup 1) = 17 / 4 := by
    rintro _ rfl hr
    refine ⟨vectorKauffman (-1) 2 (Units.mk0 (2 : ℂ) two_ne_zero) (Or.inr even_two), ?_, ?_⟩
    · change (((-1 : ℤˣ) : ℤ) : ℂ) * _ = _
      rw [hr]
      norm_num
    · rw [invariant_one]
      change (_ * vectorCap (-1) 2 (2 : ℂ) (vectorCup (-1) 2 (2 : ℂ))) ^ 1 = _
      simp only [vectorCup, Fin.sum_univ_two, map_add, map_smul, vectorCap_single]
      simp [YangBaxter.vectorWeight, YangBaxter.vectorRho]
      norm_num
  refine h _ (Units.ext ?_) rfl
  simp [vectorTwist, signUnit]
  norm_num

end Published3.KauffmanBraiding.EnhancedSanity
