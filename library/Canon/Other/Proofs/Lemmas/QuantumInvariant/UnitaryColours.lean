import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CircleEvaluation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationDagger
import Canon.Other.Proofs.QuantumInvariant.RTInvariant
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Reshetikhin–Turaev sums of unitary modular categories

In a unitary ribbon category the adjoint exchanges the dualities of a colour with scalar
endomorphisms and real nonzero dimension up to real multiples. Hence the twist of such a colour
has modulus one, the scalar of a diagram upside down is the conjugate one, and with positive
dimensions so is the value of the formula of Reshetikhin and Turaev, the signature changing sign.
-/

open CategoryTheory MonoidalCategory ExactPairing ComplexConjugate

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace RibbonCategory

variable [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]

/-- With scalar endomorphisms every form on `X ⊗ Xᘁ` is a multiple of the opposite evaluation. -/
theorem exists_smul_leftEvaluation (X : C) [HasScalarEnd_o ℂ X] (f : X ⊗ Xᘁ ⟶ 𝟙_ C) :
    ∃ z : ℂ, f = z • leftEvaluation X := by
  let _ := leftExactPairing X
  let e := tensorRightHomEquiv X (Xᘁ : C) X (𝟙_ C)
  refine ⟨endScalar ℂ (e f ≫ (λ_ X).hom), ?_⟩
  have hg : e f = endScalar ℂ (e f ≫ (λ_ X).hom) • (λ_ X).inv := by
    rw [← cancel_mono (λ_ X).hom, Linear.smul_comp, Iso.inv_hom_id, endScalar_smul_id]
  have h := e.symm_apply_apply f
  rw [hg] at h
  refine h.symm.trans ?_
  change (_ • (λ_ X).inv) ▷ (Xᘁ : C) ≫ (α_ _ _ _).hom ≫ _ ◁ leftEvaluation X ≫ (ρ_ _).hom = _
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
  congr 1
  monoidal

/-- With scalar endomorphisms every morphism `𝟙 ⟶ Xᘁ ⊗ X` is a multiple of the opposite
coevaluation. -/
theorem exists_smul_leftCoevaluation (X : C) [HasScalarEnd_o ℂ X] (f : 𝟙_ C ⟶ Xᘁ ⊗ X) :
    ∃ z : ℂ, f = z • leftCoevaluation X := by
  let _ := leftExactPairing X
  let e := tensorLeftHomEquiv (𝟙_ C) (Xᘁ : C) X X
  refine ⟨endScalar ℂ ((ρ_ X).inv ≫ e.symm f), ?_⟩
  have hg : e.symm f = endScalar ℂ ((ρ_ X).inv ≫ e.symm f) • (ρ_ X).hom := by
    rw [← cancel_epi (ρ_ X).inv, Linear.comp_smul, Iso.inv_hom_id, endScalar_smul_id]
  have h := e.apply_symm_apply f
  rw [hg] at h
  refine h.symm.trans ?_
  change (λ_ (𝟙_ C)).inv ≫ @coevaluation C _ _ Xᘁ X _ ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫
    Xᘁ ◁ (_ • (ρ_ X).hom) = _
  rw [leftExactPairing_coevaluation, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
    Linear.comp_smul, Linear.comp_smul]
  congr 1
  monoidal

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The snake of the opposite evaluation and coevaluation. -/
theorem leftCoevaluation_leftEvaluation (X : C) :
    X ◁ leftCoevaluation X ≫ (α_ X Xᘁ X).inv ≫ leftEvaluation X ▷ X =
      (ρ_ X).hom ≫ (λ_ X).inv := by
  let _ := leftExactPairing X
  rw [← leftExactPairing_coevaluation, ← leftExactPairing_evaluation]
  exact coevaluation_evaluation Xᘁ X

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A coevaluation followed by the opposite evaluation is the dimension. -/
theorem coevaluation_leftEvaluation (X : C) : η_ X Xᘁ ≫ leftEvaluation X = catDim X := by
  rw [← catTrace_id, SlicedTangle.catTrace_eq_leftEvaluation, id_whiskerRight, Category.id_comp]

end RibbonCategory

namespace UnitaryStructure

open RibbonCategory

variable [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o ℂ (𝟙_ C)] (U : UnitaryStructure C)

/-- The adjoints of the dualities of an object with scalar endomorphisms and real nonzero
dimension are those of the other orientation, times a real number and its inverse. -/
theorem exists_dagger_duality (X : C) [HasScalarEnd_o ℂ X] (hX : 𝟙 X ≠ 0)
    (hd : conj (qdim ℂ X) = qdim ℂ X) (hd0 : qdim ℂ X ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ conj a = a ∧ U.dagger (η_ X Xᘁ) = a • leftEvaluation X ∧
      U.dagger (ε_ X Xᘁ) = a⁻¹ • leftCoevaluation X := by
  obtain ⟨a, ha⟩ := exists_smul_leftEvaluation X (U.dagger (η_ X Xᘁ))
  obtain ⟨b, hb⟩ := exists_smul_leftCoevaluation X (U.dagger (ε_ X Xᘁ))
  have hab : a * b = 1 := by
    have hs := congrArg U.dagger (evaluation_coevaluation X Xᘁ)
    rw [U.dagger_comp, U.dagger_comp, U.dagger_comp,
        U.toMonoidalUnitaryStructure.dagger_whiskerLeft,
      U.toMonoidalUnitaryStructure.dagger_whiskerRight, U.dagger_associator, ha, hb,
      U.dagger_rightUnitor_inv, U.dagger_leftUnitor] at hs
    simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
      Linear.smul_comp, smul_smul, Category.assoc, leftCoevaluation_leftEvaluation] at hs
    rw [← cancel_epi (ρ_ X).inv, ← cancel_mono (λ_ X).hom] at hs
    simp only [Linear.comp_smul, Linear.smul_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id] at hs
    exact smul_left_injective ℂ hX (hs.trans (one_smul ℂ _).symm)
  have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  refine ⟨a, ha0, ?_, ha, by rw [hb, inv_eq_of_mul_eq_one_right hab]⟩
  have hr : η_ X Xᘁ ≫ U.dagger (η_ X Xᘁ) = (a * qdim ℂ X) • 𝟙 (𝟙_ C) := by
    rw [ha, Linear.comp_smul, coevaluation_leftEvaluation, mul_smul, qdim]
    exact congrArg _ (endScalar_smul_id (k := ℂ) (X := 𝟙_ C) (catDim X)).symm
  have hr' := congrArg U.dagger hr
  rw [U.dagger_comp, U.dagger_dagger, hr, U.dagger_smul] at hr'
  rw [show U.dagger (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) from U.toMonoidalUnitaryStructure.dagger_id' _] at hr'
  have h1 := endScalar_eq_iff.2 (rfl : (a * qdim ℂ X) • 𝟙 (𝟙_ C) = _)
  have h2 := endScalar_eq_iff.2 hr'
  rw [h1, map_mul, hd] at h2
  exact (mul_right_cancel₀ hd0 h2).symm

include U in
/-- The twist of an object with scalar endomorphisms and real nonzero dimension has modulus
one. -/
theorem conj_twistScalar (X : C) [HasScalarEnd_o ℂ X] (hX : 𝟙 X ≠ 0)
    (hd : conj (qdim ℂ X) = qdim ℂ X) (hd0 : qdim ℂ X ≠ 0) :
    conj (twistScalar ℂ X) = (twistScalar ℂ X)⁻¹ := by
  obtain ⟨a, ha0, har, hη, hε⟩ := U.exists_dagger_duality X hX hd hd0
  set t := twistScalar ℂ X
  have htw : (RibbonCategory.twist X).hom = t • 𝟙 X := (endScalar_smul_id _).symm
  have hlev : U.dagger (leftEvaluation X) = a⁻¹ • η_ X Xᘁ := by
    have := congrArg U.dagger hη
    rw [U.dagger_dagger, U.dagger_smul, har] at this
    rw [this, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  have hcalc : U.dagger (leftEvaluation X) = (a⁻¹ * t * conj t) • η_ X Xᘁ := by
    rw [leftEvaluation, U.dagger_comp, U.dagger_comp, htw, MonoidalLinear.smul_whiskerRight,
      U.dagger_smul, U.toMonoidalUnitaryStructure.dagger_whiskerRight,
      U.toMonoidalUnitaryStructure.dagger_id', id_whiskerRight, hε, U.dagger_braiding,
      leftCoevaluation, htw, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
    simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.assoc, smul_smul,
      Iso.hom_inv_id]
    congr 1
    ring
  have hη0 : η_ X Xᘁ ≠ 0 := fun h => hd0 <| by
    rw [qdim, ← coevaluation_leftEvaluation, h, Limits.zero_comp]
    exact endScalar_eq_iff.2 (zero_smul ℂ _).symm
  have h1 := smul_left_injective ℂ hη0 (hcalc.symm.trans hlev)
  refine eq_inv_of_mul_eq_one_right ?_
  have h2 : a⁻¹ * (t * conj t) = a⁻¹ * 1 := by rw [mul_one, ← mul_assoc]; exact h1
  exact mul_left_cancel₀ (inv_ne_zero ha0) h2

end UnitaryStructure

namespace HasPositiveDimensions

variable [RigidCategory C] [BraidedCategory C] [RibbonCategory C]

section Fusion

variable [IsFusionCategory ℂ C]

/-- The dimension of a simple object is real. -/
theorem conj_qdim (h : HasPositiveDimensions C) (X : C) [Simple X] :
    conj (qdim ℂ X) = qdim ℂ X ∧ qdim ℂ X ≠ 0 := by
  obtain ⟨r, hr, he⟩ := h X inferInstance
  have : qdim ℂ X = r := endScalar_eq_iff.2 he
  rw [this]
  exact ⟨Complex.conj_ofReal r, Complex.ofReal_ne_zero.2 hr.ne'⟩

variable [Finite (SimpleClass C)]

/-- The square roots of the dimension of the category are real. -/
theorem conj_sqrt_sphericalDim (h : HasPositiveDimensions C) {D : ℂ}
    (hD : D ^ 2 = sphericalDim ℂ C) : conj D = D := by
  have hsum : ∃ x : ℝ, 0 ≤ x ∧ sphericalDim ℂ C = x := by
    choose r hr he using fun s : SimpleClass C => h s.rep inferInstance
    refine ⟨∑ s, r s ^ 2, Finset.sum_nonneg fun s _ => sq_nonneg _, ?_⟩
    rw [sphericalDim, Complex.ofReal_sum]
    refine Finset.sum_congr (by ext; simp) fun s _ => ?_
    rw [show qdim ℂ s.rep = r s from endScalar_eq_iff.2 (he s), Complex.ofReal_pow]
  obtain ⟨x, hx, hS⟩ := hsum
  rw [hS] at hD
  rw [Complex.conj_eq_iff_im]
  have h1 : (D ^ 2).im = 0 := by rw [hD, Complex.ofReal_im]
  have h2 : 0 ≤ (D ^ 2).re := by rw [hD, Complex.ofReal_re]; exact hx
  rw [sq, Complex.mul_im] at h1
  rw [sq, Complex.mul_re] at h2
  by_contra h0
  have : D.re = 0 := by
    rcases mul_eq_zero.1 (show D.re * D.im = 0 by linarith) with h' | h'
    · exact h'
    · exact absurd h' h0
  rw [this] at h2
  nlinarith [mul_self_pos.2 h0]

/-- The Gauss sum of the inverse twists is the conjugate of the Gauss sum. -/
theorem gaussSumInv_eq_conj (h : HasPositiveDimensions C) (hU : IsUnitary C) :
    gaussSumInv ℂ C = conj (gaussSum ℂ C) := by
  obtain ⟨U⟩ := hU
  rw [gaussSum, gaussSumInv, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  obtain ⟨hd, hd0⟩ := h.conj_qdim s.rep
  rw [map_mul, map_pow, hd, U.conj_twistScalar s.rep (id_nonzero _) hd hd0]

/-- The weighted sum of a diagram upside down is the conjugate. -/
theorem colouringSum_upsideDown (h : HasPositiveDimensions C) (hU : IsUnitary C) {m : ℕ}
    (d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] []) (hd : d.IsComponentLabelled)
    (hd' : d.upsideDown.IsComponentLabelled) :
    colouringSum ℂ C d.upsideDown hd' = conj (colouringSum ℂ C d hd) := by
  obtain ⟨U⟩ := hU
  choose a ha0 har hη hε using fun s : SimpleClass C =>
    U.exists_dagger_duality s.rep (id_nonzero _) (h.conj_qdim s.rep).1 (h.conj_qdim s.rep).2
  rw [colouringSum, colouringSum, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_prod]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => (h.conj_qdim _).1.symm) ?_
  exact SlicedTangle.endScalar_eval_upsideDown (a := fun i => a (f i))
    ⟨fun i => ha0 (f i), fun i => har (f i), fun i => hη (f i), fun i => hε (f i)⟩ d

end Fusion

/-- For a unitary modular category with positive dimensions, the formula of Reshetikhin and Turaev
gives to a diagram upside down and a link with opposite signature the conjugate value. -/
theorem reshetikhinTuraevFormula_upsideDown [IsModularCategory ℂ C] [Finite (SimpleClass C)]
    (h : HasPositiveDimensions C) (hU : IsUnitary C) {D : ℂ} (hD : D ^ 2 = sphericalDim ℂ C)
    {L L' : SpatialFramedLink} (hpos : L'.sigmaPos = L.sigmaNeg)
    (hneg : L'.sigmaNeg = L.sigmaPos) {m : ℕ}
    (d : SlicedTangle (Fin m) (SlicedTangle.NoCoupon (Fin m)) [] []) (hd : d.IsComponentLabelled)
    (hd' : d.upsideDown.IsComponentLabelled) :
    reshetikhinTuraevFormula ℂ C D L' d.upsideDown hd' =
      conj (reshetikhinTuraevFormula ℂ C D L d hd) := by
  classical
  have hDr := h.conj_sqrt_sphericalDim hD
  have hg : gaussSumInv ℂ C = conj (gaussSum ℂ C) := h.gaussSumInv_eq_conj hU
  have hg' : conj (gaussSumInv ℂ C) = gaussSum ℂ C := by rw [hg, Complex.conj_conj]
  have hmul : gaussSum ℂ C * gaussSumInv ℂ C = D ^ 2 := by
    rw [gaussSum_mul_gaussSumInv (IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)), hD]
  rw [reshetikhinTuraevFormula, reshetikhinTuraevFormula, h.colouringSum_upsideDown hU d hd hd',
    hpos, hneg, map_mul, map_mul, map_inv₀, map_pow, map_zpow₀, map_div₀, hDr, hg']
  congr 2
  rw [show (L.sigmaNeg : ℤ) - L.sigmaPos = -((L.sigmaPos : ℤ) - L.sigmaNeg) by ring, zpow_neg,
    ← inv_zpow, inv_div]
  congr 1
  have hD0 : D ≠ 0 := fun h0 => sphericalDim_ne_zero_of_isUnit_sMatrix
    (IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)) (by rw [← hD, h0]; ring)
  have hgI : gaussSumInv ℂ C ≠ 0 := fun h0 => pow_ne_zero 2 hD0 (by rw [← hmul, h0, mul_zero])
  field_simp
  linear_combination -hmul

end HasPositiveDimensions

end Canon
