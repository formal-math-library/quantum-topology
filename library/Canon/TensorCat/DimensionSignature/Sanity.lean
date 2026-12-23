import Canon.TensorCat.DimensionSignature
import Canon.Lemmas.FusionMat.FibonacciConjugate
import Canon.Lemmas.NumberTheory.AlgebraicAutomorphism
import Canon.Lemmas.TensorCat.DimensionSignature
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim
import Canon.Lemmas.TensorCat.GlobalDimCenter
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.HigherCentralCharge.Signature
import Canon.TensorCat.FPdim.Sanity
import Canon.TensorCat.GlobalDim.Sanity

/-!
# Tests for signatures

* The signature of a number whose conjugate at `σ` is real and not zero is the sign of that
  conjugate; it is multiplicative on totally real numbers, it is the sign of the number for the
  identity and for rational numbers, `√5` has signature `-1` somewhere, and the signatures at
  `σ` and at `σ⁻¹` differ for some totally real number and some `σ`.
* For a fusion category `ε_σ · √(σ dim) = σ √dim`; the value is `1` at the identity, for vector
  spaces and outside fusion categories, and it is invariant under equivalence.
* It is multiplicative on Deligne products and `1` on Drinfeld centres.
* The Fibonacci category has signature `-1` somewhere, and its centre `1` everywhere.  It and
  its Galois conjugate have one
  Frobenius–Perron dimension and different signatures, so it is the global dimension that
  counts.  All three categories are rigid, so nothing here is vacuous.
-/

namespace TensorCat.DimensionSignatureSanity

universe v u u₁ u₂

open CategoryTheory MonoidalCategory FSymbol.Fibonacci

/-! ### The signature of a number -/

/-- Characterisation. Where `σ α` is real and not zero the signature times `|σ α|` is `σ α`. -/
theorem algebraicSignature_mul_norm (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (α : ℂ)
    (h : α ∈ algebraicClosure ℚ ℂ) (him : ((σ ⟨α, h⟩ : algebraicClosure ℚ ℂ) : ℂ).im = 0) :
    ((algebraicSignature σ α : ℤ) : ℂ) *
        (‖((σ ⟨α, h⟩ : algebraicClosure ℚ ℂ) : ℂ)‖ : ℝ) =
      ((σ ⟨α, h⟩ : algebraicClosure ℚ ℂ) : ℂ) := by
  set z : ℂ := ((σ ⟨α, h⟩ : algebraicClosure ℚ ℂ) : ℂ) with hz
  have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
  by_cases hneg : z.re < 0
  · rw [algebraicSignature, if_pos ⟨h, hneg⟩, hzr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg hneg]
    simp
  · rw [algebraicSignature, if_neg (fun ⟨_, h2⟩ => hneg h2), hzr, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (le_of_not_gt hneg)]
    simp

/-- Values. At the identity it is the sign of a nonzero real algebraic number. -/
theorem algebraicSignature_one (r : ℝ) (h : (r : ℂ) ∈ algebraicClosure ℚ ℂ) :
    (0 < r → algebraicSignature 1 (r : ℂ) = 1) ∧
      (r < 0 → algebraicSignature 1 (r : ℂ) = -1) := by
  refine ⟨fun hr => if_neg ?_, fun hr => if_pos ⟨h, by simpa using hr⟩⟩
  rintro ⟨h', h2⟩
  simp only [AlgEquiv.one_apply, Complex.ofReal_re] at h2
  linarith

/-- Values. A rational number has the same sign at every automorphism. -/
theorem algebraicSignature_rat (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (q : ℚ) :
    (0 < q → algebraicSignature σ (q : ℂ) = 1) ∧
      (q < 0 → algebraicSignature σ (q : ℂ) = -1) := by
  have hmem : (q : ℂ) ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap q)
  have e : ∀ h : (q : ℂ) ∈ algebraicClosure ℚ ℂ,
      ((σ ⟨(q : ℂ), h⟩ : algebraicClosure ℚ ℂ) : ℂ) = (q : ℂ) := fun h => by
    rw [show (⟨(q : ℂ), h⟩ : algebraicClosure ℚ ℂ) = algebraMap ℚ _ q from Subtype.ext rfl,
      AlgEquiv.commutes]
    rfl
  refine ⟨fun hq => if_neg ?_, fun hq => if_pos ⟨hmem, ?_⟩⟩
  · rintro ⟨h, h2⟩
    rw [e h] at h2
    simp only [Complex.ratCast_re] at h2
    have : (0 : ℝ) < q := by exact_mod_cast hq
    linarith
  · rw [e hmem, Complex.ratCast_re]
    exact_mod_cast hq

/-- Default. Zero and transcendental numbers have the value `1`. -/
theorem algebraicSignature_eq_one_default (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    algebraicSignature σ 0 = 1 ∧
      ∀ α : ℂ, α ∉ algebraicClosure ℚ ℂ → algebraicSignature σ α = 1 := by
  refine ⟨if_neg ?_, fun α h => if_neg fun ⟨h', _⟩ => h h'⟩
  rintro ⟨h, h2⟩
  rw [show (⟨(0 : ℂ), h⟩ : algebraicClosure ℚ ℂ) = 0 from rfl, map_zero] at h2
  simp at h2

/-- Property. It is multiplicative where the conjugates are real and not zero. -/
theorem algebraicSignature_mul (σ : Gal(algebraicClosure ℚ ℂ/ℚ))
    (a b : algebraicClosure ℚ ℂ) (ha : ((σ a : algebraicClosure ℚ ℂ) : ℂ).im = 0)
    (hb : ((σ b : algebraicClosure ℚ ℂ) : ℂ).im = 0) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    algebraicSignature σ ((a : ℂ) * b) = algebraicSignature σ a * algebraicSignature σ b := by
  have hab : ((σ (a * b) : algebraicClosure ℚ ℂ) : ℂ).im = 0 := by
    rw [map_mul]
    push_cast
    simp [Complex.mul_im, ha, hb]
  have h1 := algebraicSignature_mul_norm σ a a.2 ha
  have h2 := algebraicSignature_mul_norm σ b b.2 hb
  have h3 := algebraicSignature_mul_norm σ _ (a * b).2 hab
  simp only [Subtype.coe_eta] at h1 h2 h3
  rw [MulMemClass.coe_mul] at h3
  have hne : ((‖((σ (a * b) : algebraicClosure ℚ ℂ) : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
    simp [ha0, hb0]
  have key : ((algebraicSignature σ ((a : ℂ) * b) : ℤ) : ℂ) =
      ((algebraicSignature σ a * algebraicSignature σ b : ℤˣ) : ℤ) := by
    refine mul_right_cancel₀ hne (h3.trans ?_)
    rw [map_mul, MulMemClass.coe_mul, norm_mul, Complex.ofReal_mul, Units.val_mul, Int.cast_mul]
    linear_combination -(((σ b : algebraicClosure ℚ ℂ) : ℂ)) * h1 -
      ((algebraicSignature σ a : ℤ) : ℂ) * ((‖((σ a : algebraicClosure ℚ ℂ) : ℂ)‖ : ℝ) : ℂ) * h2
  exact Units.ext (Int.cast_injective key)

/-- Example. The positive number `√5` has signature `-1` at some automorphism. -/
theorem exists_algebraicSignature_sqrt_five :
    ∃ σ : Gal(algebraicClosure ℚ ℂ/ℚ), algebraicSignature σ ((Real.sqrt 5 : ℝ) : ℂ) = -1 := by
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℂ, r ^ 4 - 5 * r ^ 2 + 5 = 0 ∧
      r ^ 2 = (5 + (Real.sqrt 5 : ℝ)) / 2 := by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((5 + (Real.sqrt 5 : ℝ)) / 2 : ℂ) two_pos
    exact ⟨r, by linear_combination (r ^ 2 + (5 + (Real.sqrt 5 : ℝ)) / 2 - 5) * hr + h5 / 4, hr⟩
  -- the swap `r ↦ s` with `s² = 5 - r²` sends `√5 = 2 r² - 5` to its negative
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 - r ^ 2 : ℂ) two_pos
  obtain ⟨σ, h, -, hσ, -⟩ :=
    algebraicNumbers_exists_swap_of_quartic hr (s := s) (by rw [hs]; ring)
  refine ⟨σ, ?_⟩
  let x : algebraicClosure ℚ ℂ := ⟨r, h⟩
  have hval : ((Real.sqrt 5 : ℝ) : ℂ) = ((x ^ 2 + x ^ 2 - 5 : algebraicClosure ℚ ℂ) : ℂ) := by
    have hfive : ((5 : algebraicClosure ℚ ℂ) : ℂ) = 5 :=
      map_ofNat (algebraicClosure ℚ ℂ).val 5
    simp only [x]
    push_cast
    linear_combination -2 * hr2 + hfive
  rw [hval, algebraicSignature]
  refine if_pos ⟨SetLike.coe_mem _, ?_⟩
  simp only [Subtype.coe_eta, map_sub, map_add, map_pow, map_ofNat, x]
  push_cast
  rw [show ((5 : algebraicClosure ℚ ℂ) : ℂ) = 5 from map_ofNat (algebraicClosure ℚ ℂ).val 5,
    hσ, hs, hr2]
  simp
  linarith [Real.sqrt_pos.2 (show (0 : ℝ) < 5 by norm_num)]

/-- Example. Some number has opposite signatures at an automorphism and at its inverse. -/
theorem exists_algebraicSignature_inverse :
    ∃ (α : ℂ) (σ : Gal(algebraicClosure ℚ ℂ/ℚ)),
      algebraicSignature σ α = 1 ∧ algebraicSignature σ.symm α = -1 := by
  obtain ⟨α, h, σ, h1, -, h2⟩ := algebraicNumbers_exists_sign_inverse
  exact ⟨α, σ, if_neg fun ⟨_, h3⟩ => absurd h3 (not_lt.2 h1.le), if_pos ⟨h, h2⟩⟩

/-! ### The categorical dimension signature -/

section Fusion

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion ℂ C]

/-- The positive root of the global dimension is algebraic, and so is the dimension. -/
theorem mem_algebraicClosure : globalDim ℂ C ∈ algebraicClosure ℚ ℂ ∧
    ((Real.sqrt (globalDim ℂ C).re : ℝ) : ℂ) ∈ algebraicClosure ℚ ℂ := by
  have hp := isTotallyPositive_globalDim ℂ C
  obtain ⟨hre, heq⟩ := re_pos_and_eq_of_isTotallyPositiveB hp
  have halg : IsAlgebraic ℚ (globalDim ℂ C) := by
    by_contra h
    obtain ⟨r, hr, he⟩ := hp 0 (by rw [minpoly.eq_zero fun h' => h h'.isAlgebraic, map_zero])
    exact hr.ne' (Complex.ofReal_eq_zero.mp he.symm)
  refine ⟨mem_algebraicClosure_iff.2 halg,
    mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow two_pos ?_)⟩
  rw [← Complex.ofReal_pow, Real.sq_sqrt hre.le, ← heq]
  exact halg

/-- The conjugate of the dimension is the square of that of its root, a real number. -/
theorem exists_real_conjugate (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    ∃ s : ℝ, s ≠ 0 ∧
      ((σ ⟨_, (mem_algebraicClosure C).2⟩ : algebraicClosure ℚ ℂ) : ℂ) = s ∧
      ((σ ⟨_, (mem_algebraicClosure C).1⟩ : algebraicClosure ℚ ℂ) : ℂ) = (s ^ 2 : ℝ) := by
  have hp := isTotallyPositive_globalDim ℂ C
  obtain ⟨f, hf⟩ := Complex.exists_ringEquiv_extending σ
  obtain ⟨s, hs, hs'⟩ := exists_ne_zero_ringEquiv_sqrt_eq hp f
  obtain ⟨hre, heq⟩ := re_pos_and_eq_of_isTotallyPositiveB hp
  refine ⟨s, hs, by rw [← hf]; exact hs', ?_⟩
  rw [← hf, Complex.ofReal_pow, ← hs', ← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt hre.le,
    ← heq]

/-- Characterisation. The value of `σ` at `√dim C` is `ε_σ √(σ dim C)`. -/
theorem dimensionSignature_mul_sqrt (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    ((dimensionSignature σ C : ℤ) : ℂ) *
        (Real.sqrt ((σ ⟨_, (mem_algebraicClosure C).1⟩ : algebraicClosure ℚ ℂ) : ℂ).re : ℝ) =
      ((σ ⟨_, (mem_algebraicClosure C).2⟩ : algebraicClosure ℚ ℂ) : ℂ) := by
  obtain ⟨s, -, hs, hs2⟩ := exists_real_conjugate C σ
  have h := algebraicSignature_mul_norm σ _ (mem_algebraicClosure C).2 (by rw [hs]; simp)
  rw [hs, Complex.norm_real, Real.norm_eq_abs] at h
  rw [hs2, hs, Complex.ofReal_re, Real.sqrt_sq_eq_abs]
  exact h

/-- Value. It is `1` at the identity. -/
theorem dimensionSignature_one : dimensionSignature 1 C = 1 :=
  (algebraicSignature_one _ (mem_algebraicClosure C).2).1
    (Real.sqrt_pos.2 (re_pos_and_eq_of_isTotallyPositiveB (isTotallyPositive_globalDim ℂ C)).1)

variable {C} {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [RightRigidCategory D] [IsFusion ℂ D]

/-- Property. Monoidally equivalent fusion categories have the same signatures, for any right
duals. -/
theorem dimensionSignature_eq_of_equivalence (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear ℂ]
    [F.IsEquivalence] (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    dimensionSignature σ C = dimensionSignature σ D := by
  rw [dimensionSignature, dimensionSignature, globalDim_eq_of_equivalence ℂ F]

end Fusion

/-- Property (a) of the source. It is multiplicative on Deligne products, with no braiding. -/
theorem dimensionSignature_deligneProduct {C : Type u₁} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C] [IsFusion ℂ C] {D : Type u₂}
    [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D] [RightRigidCategory D]
    [IsFusion ℂ D] {E : Type u} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [RightRigidCategory E] [IsFusion ℂ E] {T : C × D ⥤ E} [T.Monoidal]
    (hT : IsDeligneProduct ℂ T) (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    dimensionSignature σ E = dimensionSignature σ C * dimensionSignature σ D := by
  obtain ⟨σ', hσ⟩ := Complex.exists_ringEquiv_extending σ
  refine Units.ext (Int.cast_injective (α := ℂ) ?_)
  rw [Units.val_mul, Int.cast_mul, coe_dimensionSignature_eq_sign hσ C,
    coe_dimensionSignature_eq_sign hσ D, coe_dimensionSignature_eq_sign hσ E,
    sign_ringEquiv_sqrt_globalDim_of_isDeligneProduct hT σ', SignType.coe_mul]

/-- Property (b) of the source. It is `1` on Drinfeld centres. -/
theorem dimensionSignature_drinfeldCenter (A : Type u) [Category.{v} A] [Preadditive A]
    [Linear ℂ A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear ℂ A]
    [RightRigidCategory A] [IsFusion ℂ A] [RightRigidCategory (DrinfeldCenter A)]
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) : dimensionSignature σ (DrinfeldCenter A) = 1 := by
  obtain ⟨σ', hσ⟩ := Complex.exists_ringEquiv_extending σ
  have := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ (C := A)
  refine Units.ext (Int.cast_injective (α := ℂ) ?_)
  rw [coe_dimensionSignature_eq_sign hσ, globalDim_drinfeldCenter_eq_sq ℂ A,
    sign_ringEquiv_sqrt_sq (isTotallyPositive_globalDim ℂ A) σ']
  simp

/-- Default. Outside fusion categories the value is `1`. -/
theorem dimensionSignature_of_not_isFusion (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [RightRigidCategory C] (h : ¬ IsFusion ℂ C)
    (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) : dimensionSignature σ C = 1 := by
  rw [dimensionSignature, globalDim, dif_neg h, Complex.zero_re, Real.sqrt_zero,
    Complex.ofReal_zero]
  exact (algebraicSignature_eq_one_default σ).1

/-- Value. The category of finite-dimensional vector spaces has signature `1` everywhere. -/
theorem dimensionSignature_vec (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    dimensionSignature σ (FGModuleCat.{0} ℂ) = 1 := by
  rw [dimensionSignature, GlobalDimSanity.globalDim_vec, Complex.one_re, Real.sqrt_one,
    Complex.ofReal_one]
  simpa using (algebraicSignature_rat σ 1).1 one_pos

/-- Example. The Fibonacci category has signature `-1` at some automorphism. -/
theorem exists_dimensionSignature_fib :
    ∃ (_ : RightRigidCategory (Fib complexDatum)) (σ : Gal(algebraicClosure ℚ ℂ/ℚ)),
      dimensionSignature σ (Fib complexDatum) = -1 := by
  let _ : RigidCategory (Fib complexDatum) := (Fib.nonempty_rigidCategory complexDatum).some
  have hφ : (0 : ℝ) < 2 + Real.goldenRatio := by linarith [Real.goldenRatio_pos]
  have hr : ((Real.sqrt (2 + Real.goldenRatio) : ℝ) : ℂ) ^ 4 -
      5 * ((Real.sqrt (2 + Real.goldenRatio) : ℝ) : ℂ) ^ 2 + 5 = 0 := by
    have h2 : ((Real.sqrt (2 + Real.goldenRatio) : ℝ) : ℂ) ^ 2 =
        2 + (Real.goldenRatio : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hφ.le]; simp
    have h3 : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
      exact_mod_cast Real.goldenRatio_sq
    linear_combination
      (((Real.sqrt (2 + Real.goldenRatio) : ℝ) : ℂ) ^ 2 + Real.goldenRatio - 3) * h2 + h3
  obtain ⟨σ, h, hσ⟩ := algebraicNumbers_exists_neg_of_quartic hr
  refine ⟨inferInstance, σ, ?_⟩
  rw [dimensionSignature, Fib.globalDim_complexDatum, Complex.ofReal_re, algebraicSignature]
  refine if_pos ⟨h, ?_⟩
  rw [hσ, Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
  exact Real.sqrt_pos.2 hφ

/-- Example. The Fibonacci category and its Galois conjugate have the same Frobenius–Perron
dimension and differ in signature. -/
theorem exists_dimensionSignature_fib_ne_conjugate :
    haveI := Fib.isFusion complexDatum
    haveI := Fib.isFusion conjugateDatum
    ∃ (_ : RightRigidCategory (Fib complexDatum)) (_ : RightRigidCategory (Fib conjugateDatum)),
    FPdimCat ℂ (Fib complexDatum) = FPdimCat ℂ (Fib conjugateDatum) ∧
      ∃ σ : Gal(algebraicClosure ℚ ℂ/ℚ), dimensionSignature σ (Fib complexDatum) = 1 ∧
        dimensionSignature σ (Fib conjugateDatum) = -1 := by
  let _ : RigidCategory (Fib complexDatum) := (Fib.nonempty_rigidCategory complexDatum).some
  let _ : RigidCategory (Fib conjugateDatum) := (Fib.nonempty_rigidCategory conjugateDatum).some
  have := Fib.isFusion complexDatum
  have := Fib.isFusion conjugateDatum
  have h1 : (0 : ℝ) < 2 + Real.goldenRatio := by linarith [Real.goldenRatio_pos]
  have h2 : (0 : ℝ) < 3 - Real.goldenRatio := by linarith [Real.goldenRatio_lt_two]
  have e1 : ((Real.sqrt (2 + Real.goldenRatio) : ℝ) : ℂ) ^ 2 = 2 + (Real.goldenRatio : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h1.le]; simp
  have e2 : ((Real.sqrt (3 - Real.goldenRatio) : ℝ) : ℂ) ^ 2 = 3 - (Real.goldenRatio : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h2.le]; simp
  have e3 : (Real.goldenRatio : ℂ) ^ 2 = Real.goldenRatio + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  obtain ⟨σ, h, h', hσ, hσ'⟩ := algebraicNumbers_exists_swap_of_quartic
    (r := ((Real.sqrt (2 + Real.goldenRatio) : ℝ) : ℂ))
    (s := ((Real.sqrt (3 - Real.goldenRatio) : ℝ) : ℂ))
    (by linear_combination
          (((Real.sqrt (2 + Real.goldenRatio) : ℝ) : ℂ) ^ 2 + Real.goldenRatio - 3) * e1 + e3)
    (by rw [e1, e2]; ring)
  refine ⟨inferInstance, inferInstance, (FPdimSanity.FPdimCat_fibonacci complexDatum).trans
    (FPdimSanity.FPdimCat_fibonacci conjugateDatum).symm, σ, ?_, ?_⟩
  · rw [dimensionSignature, Fib.globalDim_complexDatum, Complex.ofReal_re, algebraicSignature,
      if_neg]
    rintro ⟨_, hlt⟩
    rw [hσ, Complex.ofReal_re] at hlt
    exact absurd hlt (not_lt.2 (Real.sqrt_nonneg _))
  · rw [dimensionSignature, Fib.globalDim_conjugateDatum, Complex.ofReal_re, algebraicSignature]
    refine if_pos ⟨h', ?_⟩
    rw [hσ', Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
    exact Real.sqrt_pos.2 h1

/-- Value. The centre of the Fibonacci category has signature `1` everywhere, although the
category itself has signature `-1` somewhere. -/
theorem dimensionSignature_center_fib :
    haveI := Fib.isFusion complexDatum
    haveI := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Fib complexDatum)
    haveI := IsMultitensor.monoidalLinear (k := ℂ) (C := Fib complexDatum)
    ∃ _ : RightRigidCategory (DrinfeldCenter (Fib complexDatum)),
      ∀ σ : Gal(algebraicClosure ℚ ℂ/ℚ),
        dimensionSignature σ (DrinfeldCenter (Fib complexDatum)) = 1 := by
  have := Fib.isFusion complexDatum
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Fib complexDatum)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Fib complexDatum)
  have := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ (C := Fib complexDatum)
  let _ : RigidCategory (Fib complexDatum) := (Fib.nonempty_rigidCategory complexDatum).some
  let _ : RigidCategory (DrinfeldCenter (Fib complexDatum)) := IsMultitensor.rigidCategory ℂ _
  exact ⟨inferInstance, dimensionSignature_drinfeldCenter _⟩

end TensorCat.DimensionSignatureSanity
