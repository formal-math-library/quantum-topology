/-
Tests for the labels of bulk phases.
-/
import Canon.Lemmas.DefectTQFT.Walls.PhaseAlgebraDimension
import Canon.Lemmas.FurtherTheory.RTDefect.CliffordAlgebra
import Canon.Lemmas.TensorCat.DomainWallModels
import Canon.Lemmas.TensorCat.FactorizableUnimodular
import Canon.Lemmas.TensorCat.SwappedPairs
import Canon.TensorCat.SurfaceDefects.PhaseAlgebra
import Canon.TensorCat.SymmetricFrobenius.Sanity
import Canon.TensorCat.Condensable
import Canon.TensorCat.TwistPivotal.Sanity

/-!
# Tests for phase algebras

`ℚ` with counit `1` is a phase algebra of rational vector spaces; with counit `2` it is not
Δ-separable, and the pairs are not haploid.  Among the representations of the group with two
elements the functions on two exchanged points are a haploid Δ-separable algebra, symmetric for
the trivial twist and not for the parity.  Among super vector spaces the same algebra is the Clifford
algebra of an odd vector: it is not commutative, symmetric for the parity and not for the trivial
twist.

In general the unit is a phase algebra, and a phase algebra `A` has `η ≫ ε = dim A`, one
morphism to the unit object up to a factor, and, in a semisimple category, a dimension that is
not zero.  A commutative one is a condensable algebra.  Every pivotal structure of a braided
category is that of exactly one twist, so the notion is that of a braided pivotal category.
-/

noncomputable section

namespace TensorCat.PhaseAlgebraSanity

open CategoryTheory MonoidalCategory MonObj ComonObj SymmetricFrobeniusModels DomainWallModels

/-- `ℚ` with counit `1` is a phase algebra. -/
theorem line_isPhaseAlgebra :
    @IsPhaseAlgebra ℚ _ (FGModuleCat.{0} ℚ) _ _ _ _ _ _ (Iso.refl _) isTwist_refl
      (FGModuleCat.of ℚ (Fin 1 → ℚ)) (line 1) :=
  let _ := line 1
  ⟨finrank_hom_unit 1,
    (SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff
      isRibbon_refl_of_symmetric _).2 line_one_comul_mul_symmetric⟩

/-- The pairs are not haploid. -/
theorem pairs_not_isPhaseAlgebra :
    ¬ @IsPhaseAlgebra ℚ _ (FGModuleCat.{0} ℚ) _ _ _ _ _ _ (Iso.refl _) isTwist_refl
      (FGModuleCat.of ℚ (Fin 2 → ℚ)) pairs := fun h => by
  have := h.1
  rw [finrank_hom_unit 2] at this
  norm_num at this

/-- With counit `2` the algebra `ℚ` is haploid and not Δ-separable. -/
theorem line_two_not_isPhaseAlgebra :
    ¬ @IsPhaseAlgebra ℚ _ (FGModuleCat.{0} ℚ) _ _ _ _ _ _ (Iso.refl _) isTwist_refl
      (FGModuleCat.of ℚ (Fin 1 → ℚ)) (line (Units.mk0 2 (by norm_num))) := fun h =>
  let _ := twistPivotal (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) isTwist_refl
  let _ := line (Units.mk0 2 (by norm_num))
  line_two_not_comul_mul h.2.comul_mul

section General

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A : C}
  [FrobeniusObj A]

/-- The value of the counit on the unit is the dimension for the twist. -/
theorem unit_counit_eq_dim (hθ : IsRibbon θ) (h : IsPhaseAlgebra k θ hθ.1 A) :
    η[A] ≫ ε[A] = ribbonDim θ A :=
  DefectTQFT.Walls.unit_counit_eq_ribbonDim hθ h.2

omit [FrobeniusObj A] in
/-- The unit object is a phase algebra of every ribbon category with scalar endomorphisms of the
unit. -/
theorem unit_isPhaseAlgebra (hθ : IsRibbon θ) (hk : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1) :
    letI : FrobeniusObj (𝟙_ C) := FrobeniusObj.instTensorUnit
    IsPhaseAlgebra k θ hθ.1 (𝟙_ C) := by
  let _ : FrobeniusObj (𝟙_ C) := FrobeniusObj.instTensorUnit
  refine ⟨hk, (DefectTQFT.isDeltaSeparableSymmetric_iff hθ _).2 ⟨?_, ?_⟩⟩
  · simp [MonObj.mul_def]
  · rw [hθ.1.app_tensorUnit]
    simp [MonObj.mul_def, unitors_equal, unitors_inv_equal]

omit [FrobeniusObj A] in
/-- **Pivotal categories.**  A pivotal structure on a braided category belongs to exactly one twist,
and the phase algebras for this twist are the haploid Δ-separable symmetric Frobenius algebras of
the pivotal category. -/
theorem existsUnique_twist_and_iff (P : PivotalCategoryB C) :
    ∃! θ : 𝟭 C ≅ 𝟭 C, ∃ hθ : IsTwist θ, twistPivotal θ hθ = P ∧ ∀ (A : C) [FrobeniusObj A],
      IsPhaseAlgebra k θ hθ A ↔
        Module.finrank k (𝟙_ C ⟶ A) = 1 ∧ IsDeltaSeparableSymmetric A := by
  obtain ⟨θ, ⟨hθ, rfl⟩, hu⟩ := TwistPivotalSanity.existsUnique_twistPivotal_eq P
  exact ⟨θ, ⟨hθ, rfl, fun A _ => Iff.rfl⟩, fun θ' ⟨hθ', h, _⟩ => hu θ' ⟨hθ', h⟩⟩

/-- A commutative phase algebra is a condensable algebra: the comultiplication is a section of the
multiplication by bimodule maps. -/
theorem isCondensable [IsCommMonObj A] (hθ : IsTwist θ) (h : IsPhaseAlgebra k θ hθ A) :
    IsCondensable k A :=
  let _ := twistPivotal θ hθ
  ⟨inferInstance, ⟨Δ[A], h.2.comul_mul, (FrobeniusObj.mul_comul' A).symm,
    (FrobeniusObj.mul_comul A).symm⟩, h.1⟩

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The unit of a phase algebra is not zero, and every morphism from the algebra to the unit
object is a multiple of the counit. -/
theorem one_ne_zero_and_counit_spans (hθ : IsTwist θ) (h : IsPhaseAlgebra k θ hθ A) :
    η[A] ≠ 0 ∧ ∀ f : A ⟶ 𝟙_ C, ∃ c : k, c • ε[A] = f :=
  ⟨DefectTQFT.Walls.one_ne_zero_of_haploid h.1,
    DefectTQFT.Walls.exists_smul_counit_eq h.1⟩

/-- In a semisimple ribbon category a phase algebra is special: `η ≫ ε` and the dimension are
not zero, and `Δ ≫ μ` is the identity. -/
theorem special [IsLocallyFinite k C] [IsSemisimple C] (hθ : IsRibbon θ)
    (h : IsPhaseAlgebra k θ hθ.1 A) :
    η[A] ≫ ε[A] ≠ 0 ∧ ribbonDim θ A ≠ 0 ∧ Δ[A] ≫ μ[A] = 𝟙 A :=
  let _ := twistPivotal θ hθ.1
  ⟨DefectTQFT.Walls.unit_counit_ne_zero h.1, DefectTQFT.Walls.ribbonDim_ne_zero hθ h, h.2.1⟩

end General

/-- The zero algebra is not a phase algebra. -/
theorem zero_not_isPhaseAlgebra :
    ¬ @IsPhaseAlgebra ℚ _ (FGModuleCat.{0} ℚ) _ _ _ _ _ _ (Iso.refl _) isTwist_refl
      (FGModuleCat.of ℚ (Fin 0 → ℚ)) (FGModuleCat.weightedFrobenius ℚ fun _ => 1) := fun h => by
  have := h.1
  rw [finrank_hom_unit 0] at this
  norm_num at this

open SwappedPairs SignAlgebra

attribute [local instance] SwappedPairs.frobenius

/-- The functions on two exchanged points have only the constants as invariant vectors. -/
theorem finrank_hom_unit_exchanged : Module.finrank ℂ (𝟙_ SVec.Rep ⟶ obj) = 1 := by
  refine finrank_eq_one SwappedPairs.one ?_ fun f => ?_
  · intro h0
    have h1 := congrArg (fun t : 𝟙_ SVec.Rep ⟶ obj => (t.hom.hom.hom (1 : ℂ) : Fin 2 → ℂ) 0) h0
    exact one_ne_zero (α := ℂ) h1
  · have hf := congrArg (fun t : FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ (Fin 2 → ℂ) =>
      (t.hom.hom (1 : ℂ) : Fin 2 → ℂ) 0) (f.comm (Multiplicative.ofAdd 1))
    refine ⟨(f.hom.hom.hom (1 : ℂ) : Fin 2 → ℂ) 0, ?_⟩
    refine Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext_ring (funext fun i => ?_)))
    fin_cases i
    · exact _root_.mul_one _
    · exact (_root_.mul_one _).trans hf

/-- For the trivial twist the exchanged pairs, the sum of the trivial and the sign line, are a
phase algebra. -/
theorem exchanged_isPhaseAlgebra :
    IsPhaseAlgebra ℂ (Iso.refl (𝟭 SVec.Rep)) (isRibbon_refl_of_symmetric (C := SVec.Rep)).1 obj :=
  ⟨finrank_hom_unit_exchanged,
    (SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff
      isRibbon_refl_of_symmetric _).2 ⟨SwappedPairs.comul_mul, isSymmetric_refl⟩⟩

/-- For the parity, of dimension `0` on the exchanged pairs, they are not symmetric and so no
phase algebra, although haploid and Δ-separable. -/
theorem exchanged_parity_not_isPhaseAlgebra :
    ¬ IsPhaseAlgebra ℂ parityTwist isRibbon_parityTwist.1 obj := by
  intro h
  have hs := ((SymmetricFrobeniusSanity.isDeltaSeparableSymmetric_twistPivotal_iff
    isRibbon_parityTwist obj).1 h.2).2
  rw [isSymmetricAlgebra_iff_pairing] at hs
  have h0 := congrArg (fun t : obj ⟶ 𝟙_ SVec.Rep =>
      t.hom.hom.hom (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ)) (SwappedPairs.form_eq_zero ε[obj] hs)
  change Frobenius.weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) (Pi.single 0 1) = 0 at h0
  simp [Frobenius.weightedForm_apply] at h0

/-- The exchanged pairs have dimension `2` for the trivial twist. -/
theorem exchanged_dim :
    (ribbonDim (Iso.refl (𝟭 SVec.Rep)) obj).hom.hom.hom (1 : ℂ) = (2 : ℂ) := by
  rw [← unit_counit_eq_dim (k := ℂ) (isRibbon_refl_of_symmetric (C := SVec.Rep))
    exchanged_isPhaseAlgebra]
  change Frobenius.weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) (1 : Fin 2 → ℂ) = 2
  simp [Frobenius.weightedForm_apply]

/-- Among super vector spaces, with the parity as twist, the Clifford algebra of an odd vector is a
phase algebra, although it is not commutative. -/
theorem clifford_isPhaseAlgebra :
    letI X : SVec.1 := obj
    letI : FrobeniusObj X := SwappedPairs.frobenius
    IsPhaseAlgebra ℂ oddParityTwist isRibbon_oddParityTwist.1 X ∧ ¬ IsCommMonObj X := by
  let _ : FrobeniusObj FurtherTheory.RTDefect.clifford := SwappedPairs.frobenius
  refine ⟨⟨FurtherTheory.RTDefect.finrank_hom_clifford,
    FurtherTheory.RTDefect.isDeltaSeparableSymmetric_clifford⟩, fun h => ?_⟩
  have h1 := congrArg (fun t : FurtherTheory.RTDefect.clifford ⊗ FurtherTheory.RTDefect.clifford ⟶
    FurtherTheory.RTDefect.clifford => (t ≫ ε[FurtherTheory.RTDefect.clifford]).hom.hom.hom
      (Pi.single 0 (1 : ℂ) ⊗ₜ[ℂ] Pi.single 0 (1 : ℂ))) h.mul_comm
  simp only [Category.assoc] at h1
  have h2 := (FurtherTheory.RTDefect.clifford_braiding_pairing (Pi.single 0 1)
    (Pi.single 0 1)).symm.trans (h1.trans
      (FurtherTheory.RTDefect.clifford_pairing (Pi.single 0 1) (Pi.single 0 1)))
  simp only [Pi.single_eq_same, ne_eq, one_ne_zero, not_false_eq_true, Pi.single_eq_of_ne,
    mul_zero, add_zero, _root_.mul_one] at h2
  exact zero_ne_one (α := ℂ) h2

/-- For the trivial twist, for which its dimension is `0`, the Clifford algebra of an odd vector is
not symmetric and so no phase algebra. -/
theorem clifford_refl_not_isPhaseAlgebra :
    letI X : SVec.1 := obj
    letI : FrobeniusObj X := SwappedPairs.frobenius
    ribbonDim (Iso.refl (𝟭 SVec.1)) X = 0 ∧
      ¬ IsPhaseAlgebra ℂ (Iso.refl (𝟭 SVec.1)) (isRibbon_refl_of_symmetric (C := SVec.1)).1 X :=
  ⟨FurtherTheory.RTDefect.ribbonDim_clifford,
    fun h => FurtherTheory.RTDefect.not_isDeltaSeparableSymmetric_clifford h.2⟩

end TensorCat.PhaseAlgebraSanity

end
