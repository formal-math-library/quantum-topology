import Canon.TensorCat.VirasoroCentralCharge
import Canon.TensorCat.GaussSum.Sanity
import Canon.Lemmas.TensorCat.NormalisedModularRelation
import Canon.Lemmas.TensorCat.SymmetricModular

/-!
# Tests for the Virasoro central charge

`TensorCat.virasoroCentralCharge θ`, a class in `ℂ/8ℤ`, is computed on

* the category of finite-dimensional complex vector spaces: `c = 0`;
* the semion: `c = 1`; the toric code: `c = 0`; the three fermion category: `c = 4`;
* the graded vector spaces of `ℤ/3` with twists `1`, `ω`, `ω`, a modular category with simple
  objects that are not self-dual: `c = 2`;
* super vector spaces and the pointed categories of bicharacters, which are not modular: the
  value is the default `0`.

The general tests, in a modular category over `ℂ`:

* `coe_eq_virasoroCentralCharge_iff_identity`: the source's characterisation, for the positive
  root `D` of `dim C`: a complex number `z` represents the central charge exactly when
  `(S T)³ = e^{2πi z/8} S²` for `S = D⁻¹ s`; so the representatives are the solutions of the
  identity, and two of them differ by a multiple of `8`;
* `coe_eq_virasoroCentralCharge_iff`: `z` represents the central charge exactly when
  `e^{2πi z/8}` is the multiplicative central charge `ξ = τ⁺ / √(dim C)` of Drinfeld, Gelaki,
  Nikshych and Ostrik;
* the central charge is the class of a rational number, and it is the image in `ℂ/8ℤ` of the
  class `TensorCat.additiveCentralCharge θ` in `ℚ/8ℤ`.
-/

namespace TensorCat

namespace VirasoroCentralChargeSanity

universe v u

open CategoryTheory MonoidalCategory Matrix Pointed groupCohomology

/-! ### The characterisations -/

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The Virasoro central charge is `0` when the category with `θ` is not modular. -/
theorem virasoroCentralCharge_of_not_isModular (h : ¬ IsModular ℂ θ) :
    virasoroCentralCharge θ = 0 :=
  dif_neg fun h' => h h'.1

open Classical in
/-- **The central charge and the multiplicative central charge.**  In a modular category over
`ℂ`, a complex number `z` represents the Virasoro central charge exactly when `e^{2πi z/8}` is
the multiplicative central charge `ξ(C) = τ⁺(C) / √(dim C)`. -/
theorem coe_eq_virasoroCentralCharge_iff (h : IsModular ℂ θ) (z : ℂ) :
    (z : AddCircle (8 : ℂ)) = virasoroCentralCharge θ ↔
      Complex.exp (2 * Real.pi * Complex.I * z / 8) = centralCharge (RingHom.id ℂ) θ := by
  obtain ⟨hfin, -⟩ := h.2
  obtain ⟨hDpos, hD2⟩ := h.1.exists_pos_sqrt_premodularDim
  have hD : ((Real.sqrt (premodularDim ℂ θ).re : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hDpos.ne'
  have hτ : gaussSum ℂ θ 1 ≠ 0 := fun h0 => by
    have h1 := h.gaussSum_mul_gaussSum ℂ
    rw [h0, zero_mul, ← hD2] at h1
    exact pow_ne_zero 2 hD h1.symm
  obtain ⟨z₁, hz₁⟩ := exists_exp_two_pi_mul_div_eight_eq (div_ne_zero hτ hD)
  have hex : ∃ z : ℂ, ∃ _ : Fintype (SimpleClass C),
      ((((Real.sqrt (premodularDim ℂ θ).re : ℝ) : ℂ)⁻¹ • dualSMatrix ℂ θ) *
          twistMatrix ℂ θ) ^ 3 =
        Complex.exp (2 * Real.pi * Complex.I * z / 8) •
          (((Real.sqrt (premodularDim ℂ θ).re : ℝ) : ℂ)⁻¹ • dualSMatrix ℂ θ) ^ 2 :=
    ⟨z₁, Fintype.ofFinite _,
      (@IsModular.inv_smul_dualSMatrix_mul_twistMatrix_pow_three_eq_iff C _ _ _ _ _ _ θ
        (Fintype.ofFinite _) _ h _ hD _).2 hz₁⟩
  have hdef : virasoroCentralCharge θ = ((hex.choose : ℂ) : AddCircle (8 : ℂ)) :=
    dif_pos ⟨h, hex⟩
  obtain ⟨inst, hz₀⟩ := hex.choose_spec
  have hz₀' := (h.inv_smul_dualSMatrix_mul_twistMatrix_pow_three_eq_iff hD _).1 hz₀
  rw [hdef, ← exp_two_pi_mul_div_eight_eq_iff, hz₀', centralCharge_id]

/-- **The characterisation of the source.**  Let `C` be a modular category over `ℂ` and `D` the
positive real number with `D² = dim C`.  A complex number `z` represents the Virasoro central
charge exactly when `(S T)³ = e^{2πi z/8} S²`, where `S = D⁻¹ s` for the S-matrix `s` and `T` is
the diagonal matrix of the twists. -/
theorem coe_eq_virasoroCentralCharge_iff_identity [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (h : IsModular ℂ θ) (D : ℝ) (hD : 0 < D)
    (hD2 : (D : ℂ) ^ 2 = premodularDim ℂ θ) (z : ℂ) :
    (z : AddCircle (8 : ℂ)) = virasoroCentralCharge θ ↔
      (((D : ℂ)⁻¹ • dualSMatrix ℂ θ) * twistMatrix ℂ θ) ^ 3 =
        Complex.exp (2 * Real.pi * Complex.I * z / 8) •
          ((D : ℂ)⁻¹ • dualSMatrix ℂ θ) ^ 2 := by
  have hre : Real.sqrt (premodularDim ℂ θ).re = D := by
    rw [← hD2, ← Complex.ofReal_pow, Complex.ofReal_re, Real.sqrt_sq hD.le]
  rw [coe_eq_virasoroCentralCharge_iff h,
    h.inv_smul_dualSMatrix_mul_twistMatrix_pow_three_eq_iff (Complex.ofReal_ne_zero.2 hD.ne'),
    centralCharge_id, hre]

/-- **The identity has a solution, unique up to multiples of `8`.**  In a modular category over
`ℂ`, with the positive root `D` of `dim C`, some complex number `z` satisfies
`(S T)³ = e^{2πi z/8} S²`, and any two such numbers differ by an integer multiple of `8`. -/
theorem exists_identity_and_unique [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (h : IsModular ℂ θ) (D : ℝ) (hD : 0 < D) (hD2 : (D : ℂ) ^ 2 = premodularDim ℂ θ) :
    (∃ z : ℂ, (((D : ℂ)⁻¹ • dualSMatrix ℂ θ) * twistMatrix ℂ θ) ^ 3 =
        Complex.exp (2 * Real.pi * Complex.I * z / 8) • ((D : ℂ)⁻¹ • dualSMatrix ℂ θ) ^ 2) ∧
      ∀ z w : ℂ,
        (((D : ℂ)⁻¹ • dualSMatrix ℂ θ) * twistMatrix ℂ θ) ^ 3 =
          Complex.exp (2 * Real.pi * Complex.I * z / 8) • ((D : ℂ)⁻¹ • dualSMatrix ℂ θ) ^ 2 →
        (((D : ℂ)⁻¹ • dualSMatrix ℂ θ) * twistMatrix ℂ θ) ^ 3 =
          Complex.exp (2 * Real.pi * Complex.I * w / 8) • ((D : ℂ)⁻¹ • dualSMatrix ℂ θ) ^ 2 →
        ∃ n : ℤ, z - w = n * 8 := by
  refine ⟨?_, fun z w hz hw => ?_⟩
  · obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (virasoroCentralCharge θ)
    exact ⟨z, (coe_eq_virasoroCentralCharge_iff_identity h D hD hD2 z).1 hz⟩
  · have h1 := (coe_eq_virasoroCentralCharge_iff_identity h D hD hD2 z).2 hz
    have h2 := (coe_eq_virasoroCentralCharge_iff_identity h D hD hD2 w).2 hw
    have h3 : (z : AddCircle (8 : ℂ)) = w := h1.trans h2.symm
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h3
    obtain ⟨n, hn⟩ := h3
    exact ⟨n, by rw [← hn, zsmul_eq_mul]⟩

/-- **The central charge is rational**, and it is the image in `ℂ/8ℤ` of the additive central
charge in `ℚ/8ℤ`: in a modular category over `ℂ`, every rational number representing
`TensorCat.additiveCentralCharge θ` represents the Virasoro central charge, and there is one. -/
theorem virasoroCentralCharge_eq_additiveCentralCharge (h : IsModular ℂ θ) :
    (∃ q : ℚ, (q : AddCircle (8 : ℚ)) = additiveCentralCharge θ) ∧
      ∀ q : ℚ, (q : AddCircle (8 : ℚ)) = additiveCentralCharge θ →
        ((q : ℂ) : AddCircle (8 : ℂ)) = virasoroCentralCharge θ := by
  refine ⟨QuotientAddGroup.mk_surjective _, fun q hq => ?_⟩
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.1
    (h.isOfFinOrder_centralCharge_map (RingHom.id ℂ))
  rw [coe_eq_virasoroCentralCharge_iff h, ← chargePhase_coe, hq,
    chargePhase_additiveCentralCharge θ hn.ne' hx]

end General

/-! ### Values -/

section Values

/-- In a modular category over `ℂ` whose multiplicative central charge is `e^{2πi q/8}` for a
rational number `q`, the Virasoro central charge is the class of `q`. -/
theorem virasoroCentralCharge_eq_of_chargePhase_eq {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) (q : ℚ)
    (hq : chargePhase (q : AddCircle (8 : ℚ)) = centralCharge (RingHom.id ℂ) θ) :
    virasoroCentralCharge θ = ((q : ℂ) : AddCircle (8 : ℂ)) :=
  ((coe_eq_virasoroCentralCharge_iff h q).2 (by rw [← chargePhase_coe, hq])).symm

/-- The Virasoro central charge of finite-dimensional complex vector spaces is `0`. -/
theorem virasoroCentralCharge_vec :
    virasoroCentralCharge (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) = 0 := by
  rw [virasoroCentralCharge_eq_of_chargePhase_eq (fgModuleCat_isModular_refl ℂ) 0
    (by rw [GaussSumSanity.centralCharge_vec]; exact chargePhase_zero)]
  simp

/-- **The semion**, a modular category with twists `1` and `i`: the multiplicative central
charge is `(1 + i) / √2 = e^{2πi/8}`, and the Virasoro central charge is `1`. -/
theorem virasoroCentralCharge_semion
    (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1) :
    IsModular ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
        (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) ∧
      virasoroCentralCharge (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
        (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) = ((1 : ℂ) : AddCircle (8 : ℂ)) := by
  obtain ⟨hmod, -, hξ, -⟩ := GaussSumSanity.centralCharge_vecG_semion h₁ h₂ _ rfl
  refine ⟨hmod, ?_⟩
  rw [virasoroCentralCharge_eq_of_chargePhase_eq hmod 1 (by rw [chargePhase_one, hξ])]
  simp

/-- **The toric code**, a modular category of multiplicative central charge `1`: the Virasoro
central charge is `0`. -/
theorem virasoroCentralCharge_toric :
    IsModular ℂ (VecG.twist (VecG.toricCocycle ℂ)) ∧
      virasoroCentralCharge (VecG.twist (VecG.toricCocycle ℂ)) = 0 := by
  obtain ⟨hmod, -, -, hξ, -⟩ := GaussSumSanity.centralCharge_vecG_toric
  refine ⟨hmod, ?_⟩
  rw [virasoroCentralCharge_eq_of_chargePhase_eq hmod 0 (by rw [hξ]; exact chargePhase_zero)]
  simp

/-- **The three fermion category**, a modular category of multiplicative central charge `-1`:
the Virasoro central charge is `4`. -/
theorem virasoroCentralCharge_threeFermion :
    IsModular ℂ (VecG.twist (VecG.threeFermionCocycle ℂ)) ∧
      virasoroCentralCharge (VecG.twist (VecG.threeFermionCocycle ℂ)) =
        ((4 : ℂ) : AddCircle (8 : ℂ)) := by
  obtain ⟨hmod, -, hξ, -⟩ := GaussSumSanity.centralCharge_vecG_threeFermion
  refine ⟨hmod, ?_⟩
  rw [virasoroCentralCharge_eq_of_chargePhase_eq hmod 4 (by rw [chargePhase_four, hξ])]
  simp

/-- **Graded vector spaces of `ℤ/3`** with twists `1`, `ω`, `ω` for the cube root of unity
`ω = (-1 + √3 i)/2`, a modular category whose two non-trivial simple objects are dual to each
other and not self-dual: the multiplicative central charge is `i`, and the Virasoro central
charge is `2`. -/
theorem virasoroCentralCharge_zmod_three (h₁ : omega ^ (2 * 3) = 1) (h₂ : omega ^ (3 * 3) = 1) :
    IsModular ℂ (VecG.twist (mulAbelianCocycles₃.cyclic (n := 3) omega h₁ h₂)) ∧
      virasoroCentralCharge (VecG.twist (mulAbelianCocycles₃.cyclic (n := 3) omega h₁ h₂)) =
        ((2 : ℂ) : AddCircle (8 : ℂ)) := by
  obtain ⟨hmod, -, hξ, -⟩ := GaussSumSanity.centralCharge_vecG_zmod_three h₁ h₂ _ rfl
  refine ⟨hmod, ?_⟩
  rw [virasoroCentralCharge_eq_of_chargePhase_eq hmod 2 (by rw [chargePhase_two, hξ])]
  simp

/-- The classes `0`, `1`, `2` and `4` of `ℂ/8ℤ`, the values above, are distinct. -/
theorem coe_ne_coe :
    ((1 : ℂ) : AddCircle (8 : ℂ)) ≠ 0 ∧ ((2 : ℂ) : AddCircle (8 : ℂ)) ≠ 0 ∧
      ((4 : ℂ) : AddCircle (8 : ℂ)) ≠ 0 ∧ ((1 : ℂ) : AddCircle (8 : ℂ)) ≠ ((2 : ℂ) : _) ∧
      ((1 : ℂ) : AddCircle (8 : ℂ)) ≠ ((4 : ℂ) : _) ∧
      ((2 : ℂ) : AddCircle (8 : ℂ)) ≠ ((4 : ℂ) : _) := by
  have key : ∀ a b : ℤ, ¬ (8 ∣ a - b) →
      (((a : ℂ)) : AddCircle (8 : ℂ)) ≠ (((b : ℂ)) : AddCircle (8 : ℂ)) := by
    intro a b hab h
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨n, hn⟩ := h
    rw [zsmul_eq_mul] at hn
    have h1 : ((n * 8 : ℤ) : ℂ) = ((a - b : ℤ) : ℂ) := by push_cast; exact hn
    exact hab ⟨n, by rw [← Int.cast_injective h1]; ring⟩
  have h10 := key 1 0 (by decide)
  have h20 := key 2 0 (by decide)
  have h40 := key 4 0 (by decide)
  have h12 := key 1 2 (by decide)
  have h14 := key 1 4 (by decide)
  have h24 := key 2 4 (by decide)
  simp only [Int.cast_one, Int.cast_zero, Int.cast_ofNat] at h10 h20 h40 h12 h14 h24
  exact ⟨h10, h20, h40, h12, h14, h24⟩

/-- **Super vector spaces** are pre-modular and not modular: the Virasoro central charge takes
the default value `0`. -/
theorem virasoroCentralCharge_sVec :
    IsPremodular ℂ (VecG.twist (VecG.sVecCocycle ℂ)) ∧
      ¬ IsModular ℂ (VecG.twist (VecG.sVecCocycle ℂ)) ∧
      virasoroCentralCharge (VecG.twist (VecG.sVecCocycle ℂ)) = 0 := by
  have hn : ¬ IsModular ℂ (VecG.twist (VecG.sVecCocycle ℂ)) := fun h => by
    have h1 := (VecG.isModular_twist_iff _).1 h (Multiplicative.ofAdd 1)
      fun g => VecG.sVecCocycle_pairing _ _
    exact absurd (Multiplicative.ofAdd.injective h1) (by decide)
  exact ⟨VecG.isPremodular_twist _, hn, virasoroCentralCharge_of_not_isModular hn⟩

/-- The pointed category of a bicharacter is not a fusion category, so it is not modular for any
automorphism of its identity functor: the Virasoro central charge is the default `0`. -/
theorem virasoroCentralCharge_pointed {G : Type u} [AddCommGroup G] (b : Bicharacter G ℂ)
    (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) : virasoroCentralCharge θ = 0 :=
  virasoroCentralCharge_of_not_isModular fun h => not_isPremodular b θ h.1

end Values

end VirasoroCentralChargeSanity

end TensorCat
