import Canon.TensorCat.HigherGaussSum
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.TrivialTwist
import Canon.Lemmas.TensorCat.VecG.TwistSum

/-!
# Tests for higher Gauss sums and higher central charges

* For `n = ±1` the sum is the Gauss sum, for `n = 0` the dimension; it is periodic in `n` with
  the order of the twists and does not depend on the chosen representatives.
* For a modular category `ξ_1` is the multiplicative central charge; `|ξ_n| = 1` when
  `τ_n ≠ 0`, and `τ_n = |τ_n| ξ_n`.
* The semion has `τ_n = 1 + i^n`, so `τ_2 = 0`, `ξ_1 = (1+i)/√2` and `ξ_3 = (1-i)/√2`.  Super
  vector spaces with the trivial twist, of dimensions `1` and `-1`, have `τ_n = 2`.
-/

namespace TensorCat.HigherGaussSumSanity

universe w v u

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Link. For the exponents `±1` it is the Gauss sum. -/
theorem higherGaussSum_units (ε : ℤˣ) : higherGaussSum k θ (ε : ℤ) = gaussSum k θ ε := rfl

/-- Link. For the exponent `0` it is the dimension of the pre-modular category. -/
theorem higherGaussSum_zero : higherGaussSum k θ 0 = premodularDim k θ := by
  simp only [higherGaussSum, premodularDim, premodularDimAux, zpow_zero, one_mul]

/-- Default. Outside pre-modular categories the sum is `0`. -/
theorem higherGaussSum_of_not_isPremodular (h : ¬ IsPremodular k θ) (n : ℤ) :
    higherGaussSum k θ n = 0 :=
  if_neg h

/-- Property. When all twists are roots of unity of order dividing `N`, the sum only depends
on `n` modulo `N`. -/
theorem higherGaussSum_add_period (N : ℤ)
    (hN : ∀ a : SimpleClass C, twistScalar k θ a.out ≠ 0 ∧ twistScalar k θ a.out ^ N = 1)
    (n : ℤ) : higherGaussSum k θ (n + N) = higherGaussSum k θ n := by
  simp only [higherGaussSum]
  congr 2
  funext a
  rw [zpow_add₀ (hN a).1, (hN a).2, mul_one]

end General

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- Property. A nonzero `τ_n` is its absolute value times `ξ_n`, and `ξ_n` has absolute value
`1`. -/
theorem norm_mul_higherCentralCharge (n : ℤ) (h : higherGaussSum ℂ θ n ≠ 0) :
    ((‖higherGaussSum ℂ θ n‖ : ℝ) : ℂ) * higherCentralCharge θ n = higherGaussSum ℂ θ n ∧
      ‖higherCentralCharge θ n‖ = 1 := by
  have h0 : ((‖higherGaussSum ℂ θ n‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
  refine ⟨mul_div_cancel₀ _ h0, ?_⟩
  rw [higherCentralCharge, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 h)]

/-- Link. For a modular category `ξ_1` is the multiplicative central charge. -/
theorem higherCentralCharge_one (h : IsModular ℂ θ) :
    higherCentralCharge θ 1 = centralCharge (RingHom.id ℂ) θ := by
  obtain ⟨r, hr, -, hξ⟩ := h.1.centralCharge_mul_sqrt (RingHom.id ℂ)
  have hnorm : ‖centralCharge (RingHom.id ℂ) θ‖ = 1 :=
    (h.isOfFinOrder_centralCharge_map (RingHom.id ℂ)).norm_eq_one
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  have hτ : higherGaussSum ℂ θ 1 = centralCharge (RingHom.id ℂ) θ * (Real.sqrt r : ℝ) :=
    (higherGaussSum_units ℂ θ 1).trans (by rw [hξ, RingHom.id_apply])
  rw [higherCentralCharge, hτ, norm_mul, hnorm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), one_mul, mul_div_cancel_right₀ _ hs]

end Complex

section Models

/-- Values. The semion has `τ_n = 1 + i^n`. -/
theorem higherGaussSum_semion (n : ℤ) :
    higherGaussSum ℂ (VecG.twist VecG.semion) n = 1 + Complex.I ^ n := by
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, VecG.genTwo} := by decide
  rw [higherGaussSum, if_pos VecG.isModular_semion.1,
    VecG.finsum_simpleClass_twist VecG.semion fun t d => t ^ n * d ^ 2, huniv,
    Finset.sum_pair VecG.one_ne_genTwo, VecG.semion_braid, VecG.semion_braid,
    if_neg (fun h => VecG.one_ne_genTwo h.1), if_pos ⟨rfl, rfl⟩]
  simp [VecG.imagUnit]

/-- Values. The semion has `τ_2 = 0` and the default `ξ_2 = 0`. -/
theorem higherCentralCharge_semion_two :
    higherGaussSum ℂ (VecG.twist VecG.semion) 2 = 0 ∧
      higherCentralCharge (VecG.twist VecG.semion) 2 = 0 := by
  have h : higherGaussSum ℂ (VecG.twist VecG.semion) 2 = 0 := by
    rw [higherGaussSum_semion, zpow_ofNat, Complex.I_sq, add_neg_cancel]
  refine ⟨h, ?_⟩
  rw [higherCentralCharge, h, zero_div]

/-- Values. The semion has `ξ_1 = (1+i)/√2` and `ξ_3 = (1-i)/√2`. -/
theorem higherCentralCharge_semion :
    higherCentralCharge (VecG.twist VecG.semion) 1 = (1 + Complex.I) / (Real.sqrt 2 : ℝ) ∧
      higherCentralCharge (VecG.twist VecG.semion) 3 = (1 - Complex.I) / (Real.sqrt 2 : ℝ) := by
  constructor <;> rw [higherCentralCharge, higherGaussSum_semion]
  · rw [zpow_one, Complex.norm_def, Complex.normSq_apply]
    norm_num
  · rw [zpow_ofNat, show Complex.I ^ 3 = -Complex.I by simp [pow_succ], ← sub_eq_add_neg,
      Complex.norm_def, Complex.normSq_apply]
    norm_num

/-- Values. Super vector spaces with the trivial twist, of dimensions `1` and `-1`, have every
`τ_n` equal to `2`. -/
theorem higherGaussSum_sVec_refl (n : ℤ) :
    higherGaussSum ℂ (Iso.refl (𝟭 (VecG ℂ (toCocycle (VecG.sVecCocycle ℂ))))) n = 2 := by
  rw [higherGaussSum, if_pos (VecG.isPremodular_refl _ VecG.sVecCocycle_pairing),
    VecG.finsum_simpleClass_refl (VecG.sVecCocycle ℂ) fun t d => t ^ n * d ^ 2]
  have h : ∀ g : Multiplicative (ZMod 2),
      ((((VecG.sVecCocycle ℂ).1.2 g g)⁻¹ : ℂˣ) : ℂ) ^ 2 = 1 := by
    intro g
    have := congrArg (Units.val) (VecG.sVecCocycle_pairing (k := ℂ) g g)
    simp only [Units.val_mul, Units.val_one] at this
    rw [Units.val_inv_eq_inv_val, inv_pow, sq, this, inv_one]
  simp only [one_zpow, one_mul, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp

end Models

end TensorCat.HigherGaussSumSanity
