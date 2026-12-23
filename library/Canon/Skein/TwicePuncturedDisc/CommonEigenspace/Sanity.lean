/-
Tests for the space `W` of common eigenvectors.
-/
import Canon.Skein.TwicePuncturedDisc.CommonEigenspace
import Canon.Skein.TwicePuncturedDisc.ArcBoundaryOperators.Sanity
import Canon.Skein.TwicePuncturedDisc.DegreeSubmodule.Sanity
import Canon.Skein.TwicePuncturedDisc.PhiFour.Sanity
import Canon.Skein.TwicePuncturedDisc.Rotation.Sanity
import Canon.Lemmas.Skein.TwicePuncturedDisc.PhiHomotopy

/-!
# Tests for the space `W` of common eigenvectors

The map `monomialMap` sends a monomial to the product of the powers of the loops `x₁`, `x₂`,
`y`.  The subspace `W = commonEigenspace ξ N` lies in the image of `V_N`; the unit lies in it
exactly when `ξ ^ (2 N) = 1`, as long as `ξ⁴ ≠ -1`; for `ξ + ξ⁻¹ = 1` the loop `x₁` does not lie
in it, and no power of `x₂` does unless `ξ ^ (2 N) = 1`.  The loop `y` crosses the arc `α₁`
once: for a twelfth root of unity `ξ` with `λ₀ ≠ 0` it can lie in `W` only if
`ξ ^ (2 N) = ξ ^ 6`, and at `ξ = i` it does not lie in `W` for even `N`.

In the classical case `ξ = -1`, where `ξ⁴ = 1` is a root of unity of order `1`, the four
operators are multiplications and `W` consists of the elements of `V_N` fixed by the rotation;
for `N = 1` it is spanned by the unit, the product `x₁ x₂` and the loop `y`.
-/

noncomputable section

namespace Skein.TwicePuncturedDisc.CommonEigenspaceSanity

open ArcBoundaryOperatorsSanity

/-! ### The monomials in the loops -/

section Monomials

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The value of `monomialMap` on a monomial: the product of the powers of `x₁`, `x₂`, `y`. -/
theorem monomialMap_monomial (m : Fin 3 →₀ ℕ) :
    monomialMap R A (MvPolynomial.monomial m 1) =
      generator R A 0 ^ m 0 * generator R A 1 ^ m 1 * generator R A 2 ^ m 2 := by
  have h := (MvPolynomial.basisMonomials (Fin 3) R).constr_basis R
    (fun m => (List.ofFn fun i : Fin 3 => generator R A i ^ m i).prod) m
  rw [MvPolynomial.coe_basisMonomials] at h
  rw [monomialMap, h]
  simp [List.ofFn_succ, mul_assoc]

/-- The map `monomialMap` is the map of the same name in the tests for `Φ₄`. -/
theorem monomialMap_eq : monomialMap R A = PhiFourSanity.monomialMap R A := by
  refine (MvPolynomial.basisMonomials (Fin 3) R).ext fun m => ?_
  rw [MvPolynomial.coe_basisMonomials, monomialMap_monomial,
    PhiFourSanity.monomialMap_monomial]

/-- The polynomial `1` goes to the unit of the skein algebra. -/
theorem monomialMap_one : monomialMap R A 1 = 1 := by
  rw [monomialMap_eq, PhiFourSanity.monomialMap_one]

/-- The variables go to the loops `x₁`, `x₂`, `y`. -/
theorem monomialMap_X (i : Fin 3) : monomialMap R A (MvPolynomial.X i) = generator R A i := by
  have h := monomialMap_monomial R A (Finsupp.single i 1)
  rw [MvPolynomial.X, h]
  fin_cases i <;> simp

/-- The product `x₁ x₂` of the first two variables goes to the product of the loops `x₁`,
`x₂`. -/
theorem monomialMap_X_zero_mul_X_one :
    monomialMap R A (MvPolynomial.X 0 * MvPolynomial.X 1) =
      generator R A 0 * generator R A 1 := by
  have h := monomialMap_monomial R A (Finsupp.single 0 1 + Finsupp.single 1 1)
  have e : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 3) R) =
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  rw [e, h]
  simp

end Monomials

/-! ### The subspace `W` -/

/-- The unit of the skein algebra of the twice-punctured disc over a nonzero ring is not
zero. -/
theorem one_ne_zero_skeinAlgebra (R : Type*) [CommRing R] [Nontrivial R] (A : Rˣ) :
    (1 : SkeinAlgebra orientation R A) ≠ 0 := by
  rw [SkeinAlgebra.one_def]
  exact mk_empty_ne_zero R A

/-- The subspace `W` lies in the image of `V_N` in the skein algebra. -/
theorem commonEigenspace_le (ξ : ℂˣ) (N : ℕ) :
    commonEigenspace ξ N ≤ (degreeSubmodule ℂ N).map (monomialMap ℂ ξ) :=
  fun _ hE => hE.1

/-- The elements of `W` are fixed by the rotation `σ`. -/
theorem rotation_eq_of_mem {ξ : ℂˣ} {N : ℕ} {E : SkeinAlgebra orientation ℂ ξ}
    (hE : E ∈ commonEigenspace ξ N) : rotation ℂ ξ E = E :=
  hE.2.1

/-- **The unit lies in `W` exactly when `ξ ^ (2 N) = 1`**, as long as `λ₀ ≠ 0`.  The unit lies
in `V_N`, is fixed by `σ` and is multiplied by `λ₀` by `Φ₀`, `Φ₁`, `Φ₃`, and `Φ₄` sends it to
`x₁`; so the conditions on `Φ₁` and `Φ₄` hold exactly when the factor `ξ ^ (2 N)` is `1`.  For
`ξ⁴` a root of unity of order exactly `N` the factor is `1` or `-1`. -/
theorem one_mem_commonEigenspace_iff (ξ : ℂˣ) (N : ℕ) (h0 : lambda ξ 0 ≠ 0) :
    (1 : SkeinAlgebra orientation ℂ ξ) ∈ commonEigenspace ξ N ↔ (ξ : ℂ) ^ (2 * N) = 1 := by
  constructor
  · rintro ⟨-, -, -, -, h1, -⟩
    rw [phiOne_one_eq_lambda, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have h2 : lambda ξ 0 * (1 - (ξ : ℂ) ^ (2 * N)) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 h0
      · linear_combination -h3
    · exact absurd h1 (one_ne_zero_skeinAlgebra ℂ ξ)
  · intro h
    refine ⟨⟨1, DegreeSubmoduleSanity.one_mem_degreeSubmodule ℂ N, monomialMap_one ℂ ξ⟩,
      map_one _, phiZero_one_eq_lambda ξ, phiThree_one_eq_lambda ξ, ?_, ?_⟩
    · rw [phiOne_one_eq_lambda, h, one_mul]
    · rw [PhiFourSanity.phiFour_one, h, one_smul, mul_one]

/-- At `ξ = -1`, where `ξ⁴ = 1` is a root of unity of order `1`, the unit lies in `W` for
`N = 1`. -/
theorem one_mem_commonEigenspace_neg_one :
    (1 : SkeinAlgebra orientation ℂ (-1)) ∈ commonEigenspace (-1) 1 := by
  refine (one_mem_commonEigenspace_iff (-1) 1 ?_).2 (by norm_num)
  rw [lambda_zero_eq]
  norm_num

/-- At `ξ = i`, where `ξ⁴ = 1` is a root of unity of order `1`, the unit does not lie in `W` for
`N = 1`: here `ξ ^ (2 N) = -1`, so that `Φ₁(1) = λ₀` is not `ξ ^ (2 N) λ₀`. -/
theorem one_notMem_commonEigenspace_I :
    (1 : SkeinAlgebra orientation ℂ (Units.mk0 Complex.I Complex.I_ne_zero)) ∉
      commonEigenspace (Units.mk0 Complex.I Complex.I_ne_zero) 1 := by
  have hI : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) = Complex.I := rfl
  rw [one_mem_commonEigenspace_iff _ 1 (by rw [hI, LambdaSanity.lambda_I]; norm_num), hI,
    mul_one, Complex.I_sq]
  norm_num

/-- **The loop `x₁` does not lie in `W`** when `ξ + ξ⁻¹ = 1`: the rotation sends it to the loop
`x₂`, which is a different element. -/
theorem generator_zero_notMem_commonEigenspace (ξ : ℂˣ)
    (hξ : (ξ : ℂ) + ((ξ⁻¹ : ℂˣ) : ℂ) = 1) (N : ℕ) :
    generator ℂ ξ 0 ∉ commonEigenspace ξ N := fun h =>
  RotationSanity.rotation_generator_zero_ne ξ hξ two_ne_zero (rotation_eq_of_mem h)

/-- **No power of the loop `x₂` lies in `W` when `ξ + ξ⁻¹ = 1` and `ξ ^ (2 N) ≠ 1`**, that is,
when `ξ` is a primitive sixth root of unity and `3` does not divide `N`: here `λ₀ = 1`, and
`Φ₁` fixes the powers of `x₂`, which are not zero, instead of multiplying them by
`ξ ^ (2 N)`. -/
theorem generator_one_pow_notMem_commonEigenspace {ξ : ℂˣ}
    (hξ : (ξ : ℂ) + ((ξ⁻¹ : ℂˣ) : ℂ) = 1) {N : ℕ} (hN : (ξ : ℂ) ^ (2 * N) ≠ 1) (n : ℕ) :
    generator ℂ ξ 1 ^ n ∉ commonEigenspace ξ N := by
  rintro ⟨-, -, -, -, h1, -⟩
  have hab : (ξ : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h0 : lambda ξ 0 = 1 := by
    rw [lambda_zero_eq]
    linear_combination (-(ξ : ℂ) - ((ξ⁻¹ : ℂˣ) : ℂ) - 1) * hξ + 2 * hab
  have hne : generator ℂ ξ 1 ^ n ≠ 0 := fun h => by
    have h' := congrArg (SkeinAlgebra.augmentation orientation ℂ ξ hξ) h
    rw [map_pow, map_zero, generator, SkeinAlgebra.augmentation_mk, one_pow] at h'
    exact one_ne_zero h'
  rw [phiOne_generator_one_pow, ← neg_smul, ← lambda_zero_eq, h0, mul_one, ← sub_eq_zero,
    ← sub_smul, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact hN (by linear_combination -h1)
  · exact hne h1

/-- **The case `N = 3`.**  For `ξ + ξ⁻¹ = 1` the number `ξ` is a primitive sixth root of unity,
so that `ξ⁴` is a root of unity of order exactly `3`; here `λ₀ = 1` and `ξ ^ (2 N) = 1`, and
the unit lies in `W`. -/
theorem one_mem_commonEigenspace_of_add_inv_eq_one {ξ : ℂˣ}
    (hξ : (ξ : ℂ) + ((ξ⁻¹ : ℂˣ) : ℂ) = 1) :
    (1 : SkeinAlgebra orientation ℂ ξ) ∈ commonEigenspace ξ 3 := by
  have hab : (ξ : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h2 : (ξ : ℂ) ^ 2 = ξ - 1 := by linear_combination (ξ : ℂ) * hξ - hab
  have h3 : (ξ : ℂ) ^ 3 = -1 := by linear_combination ((ξ : ℂ) + 1) * h2
  have h0 : lambda ξ 0 = 1 := by
    rw [lambda_zero_eq]
    linear_combination (-(ξ : ℂ) - ((ξ⁻¹ : ℂˣ) : ℂ) - 1) * hξ + 2 * hab
  refine (one_mem_commonEigenspace_iff ξ 3 (by rw [h0]; exact one_ne_zero)).2 ?_
  linear_combination ((ξ : ℂ) ^ 3 - 1) * h3

/-- **An instance of the source's setting with `N = 3`.**  At the sixth root of unity
`ξ = 1/2 + (√3/2) i`, for which `ξ⁴` is a root of unity of order exactly `3`, the subspace `W`
contains the unit and does not contain the loop `x₁`: it is neither zero nor everything. -/
theorem one_mem_generator_zero_notMem_sixthRoot :
    IsPrimitiveRoot ((SixthRoot.unit : ℂ) ^ 4) 3 ∧
      (1 : SkeinAlgebra orientation ℂ SixthRoot.unit) ∈ commonEigenspace SixthRoot.unit 3 ∧
      generator ℂ SixthRoot.unit 0 ∉ commonEigenspace SixthRoot.unit 3 := by
  refine ⟨?_, one_mem_commonEigenspace_of_add_inv_eq_one SixthRoot.unit_add_inv,
    generator_zero_notMem_commonEigenspace _ SixthRoot.unit_add_inv 3⟩
  have e : (SixthRoot.unit : ℂ) ^ 4 = ((SixthRoot.unit : ℂ) ^ 2) ^ 2 := by ring
  rw [e]
  exact SixthRoot.isPrimitiveRoot_sq.pow_of_coprime 2 (by decide)

/-- Two subspaces `W` with the same factor `ξ ^ (2 N)` are nested as the spaces `V_N` are. -/
theorem commonEigenspace_mono_of_pow_eq (ξ : ℂˣ) {M N : ℕ} (hMN : M ≤ N)
    (h : (ξ : ℂ) ^ (2 * M) = (ξ : ℂ) ^ (2 * N)) :
    commonEigenspace ξ M ≤ commonEigenspace ξ N := by
  rintro E ⟨hE, h1, h2, h3, h4, h5⟩
  refine ⟨Submodule.map_mono (DegreeSubmoduleSanity.degreeSubmodule_mono ℂ hMN) hE, h1, h2, h3,
    ?_, ?_⟩
  · rw [h4, h]
  · rw [h5, h]

/-! ### The loop around both holes and the factor `ξ ^ (2 N)` -/

/-- **If the loop `y` lies in `W`, then `ξ ^ (2 N) = ξ ^ 6`**, for a twelfth root of unity `ξ`
with `λ₀ ≠ 0`.  The loop `y` around both holes crosses the arc `α₁` once, and in `ℝ³` the skein
`Φ₁(y)` is a Hopf link: the linking functional takes the value `λ₀² ξ⁶` on it, and the value
`ξ ^ (2 N) λ₀²` on `ξ ^ (2 N) λ₀ y`. -/
theorem pow_eq_of_generator_two_mem_commonEigenspace {ξ : ℂˣ} (hξ : ξ ^ 12 = 1)
    (h0 : lambda ξ 0 ≠ 0) {N : ℕ} (h : generator ℂ ξ 2 ∈ commonEigenspace ξ N) :
    (ξ : ℂ) ^ (2 * N) = (ξ : ℂ) ^ 6 := by
  obtain ⟨-, -, -, -, h1, -⟩ := h
  have e1 := linking_phiOne_generator_two ℂ ξ hξ
  rw [h1, map_smul, map_smul, GeneratorsSanity.linking_generator ξ hξ 2, smul_eq_mul] at e1
  have hl : lambda ξ 0 = -(ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2 := by
    rw [lambda_zero_eq]
    ring
  rw [← hl] at e1
  have e2 : lambda ξ 0 ^ 2 * ((ξ : ℂ) ^ (2 * N) - (ξ : ℂ) ^ 6) = 0 := by
    linear_combination e1
  rcases mul_eq_zero.1 e2 with e3 | e3
  · exact absurd ((pow_eq_zero_iff two_ne_zero).1 e3) h0
  · exact sub_eq_zero.1 e3

/-- **At `ξ = i` the loop `y` does not lie in `W` for even `N`.**  There `ξ ^ (2 N) = 1`, so
that the condition on `Φ₁` asks for `Φ₁(y) = λ₀ y`; but `y` crosses the arc `α₁`, and
`ξ ^ (2 N)` would have to be `ξ ^ 6 = -1`.  (For `N = 1`, where `ξ ^ (2 N) = -1`, Proposition
6.3 of the source puts `y = T₁(y)` in `W`; this is not proved here.) -/
theorem generator_two_notMem_commonEigenspace_I {N : ℕ} (hN : Even N) :
    generator ℂ (Units.mk0 Complex.I Complex.I_ne_zero) 2 ∉
      commonEigenspace (Units.mk0 Complex.I Complex.I_ne_zero) N := by
  intro h
  have hI : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) = Complex.I := rfl
  have h12 : (Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) ^ 12 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one, hI,
      show (12 : ℕ) = 4 * 3 by norm_num, pow_mul, Complex.I_pow_four, one_pow])
  have e := pow_eq_of_generator_two_mem_commonEigenspace h12
    (by rw [hI, LambdaSanity.lambda_I]; norm_num) h
  obtain ⟨k, rfl⟩ := hN
  rw [hI, show 2 * (k + k) = 4 * k by ring, pow_mul, Complex.I_pow_four, one_pow,
    show (6 : ℕ) = 4 + 2 by norm_num, pow_add, Complex.I_pow_four, Complex.I_sq] at e
  norm_num at e

/-! ### The classical case `ξ = -1` -/

/-- **At `A = -1` the operator `Φ₄` is the multiplication by the loop `x₁`.** -/
theorem phiFour_neg_one (R : Type*) [CommRing R] (E : SkeinAlgebra orientation R (-1)) :
    phiFour R (-1) E = generator R (-1) 0 * E := by
  have h := unionRight_neg_one_eq_mul R (G := stripPush phiFourProfile)
    (w := fun z => heightSquash (1, z)) (contDiff_stripPush contDiff_phiFourProfile).continuous
    (stripPush_zero _) (fun u hu p hp => stripPush_phiFourProfile_mem hu hp)
    contMDiff_phiFourShrink injective_phiFourShrink preserves_phiFourShrink
    (K := PhiFourSanity.phiFourKnot) disjoint_range_phiFourShrink E
  rw [PhiFourSanity.phiFour_eq_unionRight]
  refine h.trans ?_
  rw [PhiFourSanity.mk_phiFourKnot]

/-- **The classical case.**  At `ξ = -1` the four operators are multiplications, by `-2 = λ₀`
and by `x₁`, and the factor `ξ ^ (2 N)` is `1`: the subspace `W` consists of the elements of
`V_N` that are fixed by the rotation. -/
theorem mem_commonEigenspace_neg_one {N : ℕ} {E : SkeinAlgebra orientation ℂ (-1)} :
    E ∈ commonEigenspace (-1) N ↔
      E ∈ (degreeSubmodule ℂ N).map (monomialMap ℂ (-1)) ∧ rotation ℂ (-1) E = E := by
  have h0 : lambda ((-1 : ℂˣ) : ℂ) 0 = -2 := by
    rw [LambdaSanity.lambda_zero]
    norm_num
  have h1 : ((-1 : ℂˣ) : ℂ) ^ (2 * N) = 1 := by
    rw [pow_mul]
    norm_num
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_, ?_, ?_, ?_⟩⟩
  · rw [phiZero_neg_one, h0]
  · rw [phiThree_neg_one, h0]
  · rw [phiOne_neg_one, h1, one_mul, h0]
  · rw [phiFour_neg_one, h1, one_smul]

/-- At `ξ = -1` the loop `y` around both holes lies in `W` for `N = 1`. -/
theorem generator_two_mem_commonEigenspace_neg_one :
    generator ℂ (-1) 2 ∈ commonEigenspace (-1) 1 :=
  mem_commonEigenspace_neg_one.2
    ⟨⟨MvPolynomial.X 2, (DegreeSubmoduleSanity.X_two_mem_degreeSubmodule_iff ℂ 1).2 le_rfl,
      monomialMap_X ℂ (-1) 2⟩, (RotationSanity.rotation_generator (-1)).2.2⟩

/-- At `ξ = -1` the product `x₁ x₂` of the loops around the two holes, which the rotation
exchanges, lies in `W` for `N = 1`. -/
theorem generator_zero_mul_generator_one_mem_commonEigenspace_neg_one :
    generator ℂ (-1) 0 * generator ℂ (-1) 1 ∈ commonEigenspace (-1) 1 := by
  refine mem_commonEigenspace_neg_one.2
    ⟨⟨MvPolynomial.X 0 * MvPolynomial.X 1,
      (DegreeSubmoduleSanity.X_zero_mul_X_one_mem_degreeSubmodule_iff ℂ 1).2 le_rfl,
      monomialMap_X_zero_mul_X_one ℂ (-1)⟩, ?_⟩
  rw [map_mul, (RotationSanity.rotation_generator (-1)).1,
    (RotationSanity.rotation_generator (-1)).2.1]
  exact (GeneratorsSanity.commute_generator (-1) 1 0).eq

/-- **The classical case for `N = 1`**: at `ξ = -1` the subspace `W` is spanned by the unit, the
product `x₁ x₂` and the loop `y`. -/
theorem commonEigenspace_neg_one_one :
    commonEigenspace (-1) 1 = Submodule.span ℂ
      {1, generator ℂ (-1) 0 * generator ℂ (-1) 1, generator ℂ (-1) 2} := by
  refine le_antisymm (fun E hE => ?_) (Submodule.span_le.2 ?_)
  · have h := commonEigenspace_le (-1) 1 hE
    rw [DegreeSubmoduleSanity.degreeSubmodule_one, Submodule.map_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl
    · exact Or.inl (monomialMap_one ℂ (-1))
    · exact Or.inr (Or.inl (monomialMap_X_zero_mul_X_one ℂ (-1)))
    · exact Or.inr (Or.inr (monomialMap_X ℂ (-1) 2))
  · rintro _ (rfl | rfl | rfl)
    · exact one_mem_commonEigenspace_neg_one
    · exact generator_zero_mul_generator_one_mem_commonEigenspace_neg_one
    · exact generator_two_mem_commonEigenspace_neg_one

end Skein.TwicePuncturedDisc.CommonEigenspaceSanity

end
