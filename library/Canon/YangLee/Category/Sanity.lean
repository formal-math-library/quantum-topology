/-
Tests for the Galois conjugates of the Fibonacci category.
-/
import Canon.Lemmas.FusionMat.FibonacciGalois
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.YangLee.Automorphism
import Canon.Lemmas.YangLee.FibonacciUnitary
import Canon.YangLee.Category
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Tests for the Galois conjugates of the Fibonacci category

The simple objects, fusion rules, twists, dimension, every F-symbol and the R-symbols are those
of the source with `σ` applied; for `σ = id` the category is the unitary Fibonacci category and
for `σ √5 = -√5`, which some automorphism satisfies, the dimension of `τ` is negative and the
F-matrix is the Yang-Lee one `[[-φ, ±i√φ], [±i√φ, φ]]`.
-/

noncomputable section

namespace YangLee.CategorySanity

open CategoryTheory MonoidalCategory TensorCat YangLee.FibonacciConjugate FSymbol.Fibonacci

variable (σ : ℂ →+* ℂ)

/-- `ζ = e^{πi/5}` raised to a power. -/
theorem zeta_pow (n : ℕ) : zeta ^ n = Complex.exp ((n : ℂ) * (Real.pi * Complex.I / 5)) := by
  rw [zeta, ← Complex.exp_nat_mul]

/-- `ζ⁴ = e^{4πi/5}`. -/
theorem zeta_pow_four : zeta ^ 4 = Complex.exp (4 * Real.pi * Complex.I / 5) := by
  rw [zeta_pow]; push_cast; ring_nf

/-- `ζ⁶ = e^{-4πi/5}`. -/
theorem zeta_pow_six : zeta ^ 6 = Complex.exp (-(4 * Real.pi * Complex.I / 5)) := by
  rw [zeta_pow, show (((6 : ℕ) : ℂ)) * (Real.pi * Complex.I / 5) =
    -(4 * Real.pi * Complex.I / 5) + 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- `ζ³ = e^{3πi/5}`. -/
theorem zeta_pow_three : zeta ^ 3 = Complex.exp (3 * Real.pi * Complex.I / 5) := by
  rw [zeta_pow]; push_cast; ring_nf

/-- `ζ - ζ⁴ - 1` is the inverse of the golden ratio. -/
theorem zeta_sub_eq_inv_goldenRatio : zeta - zeta ^ 4 - 1 = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
  rw [zeta_invPhi]
  congr 1
  rw [Real.cos_pi_div_five, Real.inv_goldenRatio, Real.goldenConj]
  ring

/-- The category is rigid. -/
theorem nonempty_rightRigidCategory : Nonempty (RightRigidCategory (FibonacciConjugate σ).Obj) :=
  let ⟨r⟩ := Fib.nonempty_rigidCategory (conjugateParameters σ)
  ⟨r.toRightRigidCategory⟩

/-- The category is a fusion category with the fusion rules `τ ⊗ τ = 1 ⊕ τ`. -/
theorem hasFusionRules_label : HasFusionRules ℂ FusionRules.fibonacci (label σ) :=
  Fib.hasFusionRules (conjugateParameters σ)

/-- The label `0` is the unit object. -/
theorem nonempty_label_zero_iso : Nonempty (label σ 0 ≅ 𝟙_ (FibonacciConjugate σ).Obj) :=
  ⟨Iso.refl _⟩

/-- The label `1` is not the unit object. -/
theorem isEmpty_label_one_iso : IsEmpty (label σ 1 ≅ 𝟙_ (FibonacciConjugate σ).Obj) :=
  ⟨fun i => absurd ((hasFusionRules_label σ).2.2.1 1 0 ⟨i⟩) (by decide)⟩

/-- The twist is balancing, before any duals are chosen. -/
theorem isTwist_twist : IsTwist (twist σ) :=
  Fib.isTwist_twist (conjugateParameters σ) (cyclotomic_sigma_zeta σ) (by simp [conjugateParameters])

/-- The twist is `1` on the unit and `σ (e^{4πi/5})` on `τ`. -/
theorem twistScalar_label (i : Fin 2) :
    twistScalar ℂ (twist σ) (label σ i) =
      if i = 1 then σ (Complex.exp (4 * Real.pi * Complex.I / 5)) else 1 := by
  have h := Fib.twistScalar_obj (conjugateParameters σ) (z := σ zeta) (cyclotomic_sigma_zeta σ) i
  refine h.trans ?_
  rw [← zeta_pow_four, map_pow]
  fin_cases i <;> simp [Fib.twistUnit]

/-- The twist of Fibonacci at `τ` is `e^{4πi/5}`. -/
theorem twistScalar_tau_id :
    twistScalar ℂ (twist (RingHom.id ℂ)) (label (RingHom.id ℂ) 1) =
      Complex.exp (4 * Real.pi * Complex.I / 5) := by
  simpa using twistScalar_label (RingHom.id ℂ) 1

/-- The basis vector of the channel `u` of `s ⊗ t`. -/
def channelIn (s t u : Fin 2) : label σ u ⟶ label σ s ⊗ label σ t :=
  FusionMat.vec fusion s t u

/-- The dual basis vector of the channel `u` of `s ⊗ t`. -/
def channelOut (s t u : Fin 2) : label σ s ⊗ label σ t ⟶ label σ u :=
  FusionMat.covec fusion s t u

/-- The associator on `τ ⊗ τ ⊗ τ` has the entry `σ (φ⁻¹)` between the channels `1` and `1`. -/
theorem associator_tau :
    channelIn σ 0 1 1 ≫
        channelIn σ 1 1 0 ▷ label σ 1 ≫
          (α_ (label σ 1) (label σ 1) (label σ 1)).hom ≫
            label σ 1 ◁ channelOut σ 1 1 0 ≫
              channelOut σ 1 0 1 =
      σ ((Real.goldenRatio⁻¹ : ℝ) : ℂ) • 𝟙 (label σ 1) := by
  have hF : (Fib.realization (conjugateParameters σ)).fSymbol 1 1 1 1 0 0 =
      σ ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    rw [Fib.realization_fSymbol, ← zeta_sub_eq_inv_goldenRatio]
    simp [FSymbol.Fibonacci.fSymbol, fusion, conjugateParameters]
  rw [← hF]
  exact (Fib.realization (conjugateParameters σ)).eq_coeff_smul 1 _

/-- The square root of `φ⁻¹` used by the presentation is the positive one. -/
theorem sqrtInvPhi_eq : sqrtInvPhi = (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ) := by
  rw [sqrtInvPhi, ← Real.sqrt_inv]
  congr 2
  rw [Real.cos_pi_div_five, Real.inv_goldenRatio, Real.goldenConj]
  ring

/-- Every matrix entry of the associator: on `τ ⊗ τ ⊗ τ → τ` it is the matrix
`σ [[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]` in the channels `1, τ`, and on every other admissible
label it is `1`. -/
theorem associator_entries (s t u v x y : Fin 2)
    (h : fusion s t x = true ∧ fusion x u v = true ∧ fusion t u y = true ∧ fusion s y v = true) :
    channelIn σ x u v ≫
        channelIn σ s t x ▷ label σ u ≫
          (α_ (label σ s) (label σ t) (label σ u)).hom ≫
            label σ s ◁ channelOut σ t u y ≫
              channelOut σ s y v =
      (if s = 1 ∧ t = 1 ∧ u = 1 ∧ v = 1 then
          (if x = y then (if x = 0 then σ ((Real.goldenRatio⁻¹ : ℝ) : ℂ)
            else -σ ((Real.goldenRatio⁻¹ : ℝ) : ℂ))
          else σ (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ))
        else 1) • 𝟙 (label σ v) := by
  have hF : (Fib.realization (conjugateParameters σ)).fSymbol s t u v x y =
      if s = 1 ∧ t = 1 ∧ u = 1 ∧ v = 1 then
          (if x = y then (if x = 0 then σ ((Real.goldenRatio⁻¹ : ℝ) : ℂ)
            else -σ ((Real.goldenRatio⁻¹ : ℝ) : ℂ))
          else σ (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ))
        else 1 := by
    rw [Fib.realization_fSymbol, ← zeta_sub_eq_inv_goldenRatio, ← sqrtInvPhi_eq]
    unfold FSymbol.Fibonacci.fSymbol
    rw [if_pos (by simpa using h)]
    fin_cases x <;> fin_cases y <;> simp [conjugateParameters]
  rw [← hF]
  exact (Fib.realization (conjugateParameters σ)).eq_coeff_smul v _

/-- When `σ √5 = -√5` the matrix is the Yang-Lee F-matrix `[[-φ, ±i√φ], [±i√φ, φ]]`. -/
theorem yangLee_fMatrix (hσ : σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ)) :
    σ ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = -(Real.goldenRatio : ℂ) ∧
      (σ (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ) = Complex.I * ((√Real.goldenRatio : ℝ) : ℂ) ∨
        σ (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ) = -(Complex.I * ((√Real.goldenRatio : ℝ) : ℂ))) := by
  have ha : σ ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = -(Real.goldenRatio : ℂ) := by
    rw [Real.inv_goldenRatio, Real.goldenConj, Real.goldenRatio]
    push_cast
    simp only [map_neg, map_div₀, map_sub, map_one, map_ofNat, hσ]
    ring
  refine ⟨ha, sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
  rw [← map_pow, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt Real.goldenRatio_pos.le, ha, mul_pow,
    Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt Real.goldenRatio_pos.le]
  ring

/-- The braiding acts on the channel `1` of `τ ⊗ τ` by `σ (e^{-4πi/5})`. -/
theorem braiding_tau_one :
    channelIn σ 1 1 0 ≫
        (β_ (label σ 1) (label σ 1)).hom =
      σ (Complex.exp (-(4 * Real.pi * Complex.I / 5))) •
        channelIn σ 1 1 0 := by
  rw [← zeta_pow_six, map_pow]
  exact FusionMat.vec_braidHom symmFusion (rSymbol (σ zeta ^ 6) (σ zeta ^ 3)) 1 1 0

/-- The braiding acts on the channel `τ` of `τ ⊗ τ` by `σ (e^{3πi/5})`. -/
theorem braiding_tau_tau :
    channelIn σ 1 1 1 ≫
        (β_ (label σ 1) (label σ 1)).hom =
      σ (Complex.exp (3 * Real.pi * Complex.I / 5)) •
        channelIn σ 1 1 1 := by
  rw [← zeta_pow_three, map_pow]
  exact FusionMat.vec_braidHom symmFusion (rSymbol (σ zeta ^ 6) (σ zeta ^ 3)) 1 1 1

/-- With the duals recorded in the ribbon category itself, the dimension of `τ` is `σ φ`, which
is negative when `σ √5 = -√5`: that conjugate is not the Fibonacci category. -/
theorem ribbonScalarDim_recorded_duals (hσ : σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ)) :
    ribbonScalarDim ℂ (FibonacciConjugate σ).twist (label σ 1) = σ (Real.goldenRatio : ℂ) ∧
      (σ (Real.goldenRatio : ℂ)).re < 0 := by
  have h := @Fib.ribbonScalarDim_obj ℂ _ (conjugateParameters σ) (σ zeta)
    (cyclotomic_sigma_zeta σ) (by simp [conjugateParameters]) (FibonacciConjugate σ).rightRigid 1
  refine ⟨h.trans ?_, ?_⟩
  · rw [if_pos rfl]
    change (σ (zeta - zeta ^ 4 - 1))⁻¹ = _
    rw [zeta_sub_eq_inv_goldenRatio, ← map_inv₀, Complex.ofReal_inv, inv_inv]
  · have e : σ (Real.goldenRatio : ℂ) = (((1 - √5) / 2 : ℝ) : ℂ) := by
      rw [Real.goldenRatio]
      push_cast
      rw [map_div₀, map_add, map_one, map_ofNat, hσ, sub_eq_add_neg]
    rw [e, Complex.ofReal_re]
    exact one_sub_sqrt_five_div_two_neg

variable [r : RightRigidCategory (FibonacciConjugate σ).Obj]

omit r in
/-- The parameter `a` is `z - z⁴ - 1` for the image `z` of `ζ`. -/
theorem conjugateParameters_a :
    (conjugateParameters σ).a = σ zeta - σ zeta ^ 4 - 1 := by
  simp [conjugateParameters]

/-- The twist is a ribbon structure. -/
theorem isRibbon_twist : IsRibbon (twist σ) :=
  @Fib.isRibbon_twist ℂ _ (conjugateParameters σ) (σ zeta) (cyclotomic_sigma_zeta σ)
    (conjugateParameters_a σ) r

/-- The category is modular. -/
theorem isModularTensorCategory_twist : IsModularTensorCategory ℂ (twist σ) :=
  @Fib.isModularTensorCategory ℂ _ (conjugateParameters σ) (σ zeta) (cyclotomic_sigma_zeta σ)
    (conjugateParameters_a σ) r (by norm_num)

/-- The dimension of `τ` is `σ φ`. -/
theorem ribbonScalarDim_tau :
    ribbonScalarDim ℂ (twist σ) (label σ 1) = σ (Real.goldenRatio : ℂ) := by
  have h := @Fib.ribbonScalarDim_obj ℂ _ (conjugateParameters σ) (σ zeta)
    (cyclotomic_sigma_zeta σ) (conjugateParameters_a σ) r 1
  refine h.trans ?_
  rw [if_pos rfl]
  change (σ (zeta - zeta ^ 4 - 1))⁻¹ = _
  rw [zeta_sub_eq_inv_goldenRatio, ← map_inv₀, Complex.ofReal_inv, inv_inv]

/-- When `σ √5 = -√5` the dimension of `τ` is the negative number `(1 - √5)/2`. -/
theorem ribbonScalarDim_tau_yangLee (hσ : σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ)) :
    ribbonScalarDim ℂ (twist σ) (label σ 1) = (((1 - √5) / 2 : ℝ) : ℂ) ∧ (1 - √5) / 2 < 0 := by
  refine ⟨?_, one_sub_sqrt_five_div_two_neg⟩
  rw [ribbonScalarDim_tau, Real.goldenRatio]
  push_cast
  rw [map_div₀, map_add, map_one, map_ofNat, hσ, sub_eq_add_neg]

/-- Some automorphism of `ℂ` gives a Yang-Lee category. -/
theorem exists_yangLee :
    ∃ σ : ℂ ≃+* ℂ, σ ((√5 : ℝ) : ℂ) = -((√5 : ℝ) : ℂ) :=
  exists_ringEquiv_sqrt_five

/-- For `σ = id` the dimension of `τ` is `φ`. -/
theorem ribbonScalarDim_tau_id [RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj] :
    ribbonScalarDim ℂ (twist (RingHom.id ℂ)) (label (RingHom.id ℂ) 1) = (Real.goldenRatio : ℂ) :=
  ribbonScalarDim_tau (RingHom.id ℂ)

/-- For `σ = id` the category is unitary. -/
theorem isUnitaryRibbon_twist_id [RightRigidCategory (FibonacciConjugate (RingHom.id ℂ)).Obj] :
    IsUnitaryRibbon (twist (RingHom.id ℂ)) :=
  isUnitaryRibbon_id

end YangLee.CategorySanity

end
