import Canon.TensorCat.FRS.SpecialFrobenius
import Canon.Lemmas.Frobenius.Examples
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.TensorCat.FRS.FGFrobenius
import Canon.Lemmas.TensorCat.FRS.PairingCurry
import Canon.Lemmas.TensorCat.FRS.SymmetricPairing
import Canon.Lemmas.Frobenius.TensorSquare
import Canon.Lemmas.ModifiedTrace.TwistedDuality
import Canon.Lemmas.TensorCat.PointedLinear
import Canon.Lemmas.TensorCat.CondensationDim.AlgebraDim
import Canon.Lemmas.TensorCat.SignAlgebra
import Canon.Lemmas.TensorCat.SwappedPairs
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.Ribbon.Sanity
import Canon.TensorCat.SymmetricFrobenius
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for special symmetric Frobenius algebras

Symmetry is the invariance of the pairing under the braiding followed by the twist.  Examples:
the unit object, the matrix algebra with the trace, and the pairs of super vector spaces with the
parity as twist.  Non-examples: a wrong twist on the unit,
a twist that is no ribbon structure, the twisted trace, the dual numbers, the zero algebra and
unequally weighted pairs.
-/

namespace TensorCat.SpecialFrobeniusSanity

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj Limits

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- For a ribbon structure the coevaluation of the second duality is that of the pairing of the
dual with the object twisted by `θ`. -/
theorem coevaluationTwisted_eq_twistedPairing (hθ : IsRibbon θ) (X : C) :
    coevaluationTwisted θ X =
      @ExactPairing.coevaluation C _ _ Xᘁ X (TensorCat.twistedPairing θ X) :=
  ModifiedTrace.coevaluation_comp_braiding_comp_twist hθ X

/-- An algebra with a form is symmetric exactly when its pairing is unchanged by the braiding
followed by the twist on the first factor. -/
theorem isSymmetricAlgebra_iff (A : C) [MonObj A] (f : A ⟶ 𝟙_ C) :
    IsSymmetricAlgebra A θ f ↔ (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ f = μ[A] ≫ f := by
  have hl : pairingMapLeft A θ f =
      pairingCurry A ((β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ f) :=
    (pairingCurry_braiding A (θ.hom.app A) (μ[A] ≫ f)).symm
  rw [IsSymmetricAlgebra, hl]
  exact ⟨fun h => (pairingCurry_injective A h).symm, fun h => congrArg (pairingCurry A) h.symm⟩

/-- A commutative algebra on which the twist is trivial is symmetric, for every form. -/
theorem isSymmetricAlgebra_of_commutative (A : C) [MonObj A]
    (hc : (β_ A A).hom ≫ μ[A] = μ[A]) (hθ : θ.hom.app A = 𝟙 A) (f : A ⟶ 𝟙_ C) :
    IsSymmetricAlgebra A θ f := by
  rw [isSymmetricAlgebra_iff, hθ]
  simp only [Functor.id_obj, id_whiskerRight, Category.id_comp]
  rw [← Category.assoc, hc]

/-- Whatever automorphism `θ` of the identity functor, the twisted coevaluation is that of an
exact pairing of the dual with the object: a left duality on the same dual objects. -/
theorem exists_exactPairing_coevaluationTwisted (X : C) :
    ∃ p : ExactPairing (Xᘁ : C) X,
      @ExactPairing.coevaluation C _ _ (Xᘁ : C) X p = coevaluationTwisted θ X := by
  let _ : ExactPairing (Xᘁ : C) X :=
    @BraidedCategory.exactPairing_swap C _ _ (reverseBraiding C) X (Xᘁ : C) _
  exact ⟨exactPairingCongrRight (show X ≅ X from (θ.app X).symm), Category.assoc _ _ _⟩

/-- That left duality sends a morphism to the same morphism as the right duality does: the
category is sovereign. -/
theorem coevaluationTwisted_naturality {X Y : C} (f : X ⟶ Y) :
    coevaluationTwisted θ X ≫ (Xᘁ : C) ◁ f = coevaluationTwisted θ Y ≫ (fᘁ) ▷ Y := by
  have h : η_ X (Xᘁ : C) ≫ f ▷ (Xᘁ : C) = η_ Y (Yᘁ : C) ≫ Y ◁ (fᘁ) :=
    (coevaluation_comp_rightAdjointMate f).symm
  have hθ : θ.hom.app X ≫ f = f ≫ θ.hom.app Y := (θ.hom.naturality f).symm
  simp only [coevaluationTwisted, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, hθ, MonoidalCategory.whiskerLeft_comp,
    ← BraidedCategory.braiding_naturality_left_assoc, reassoc_of% h,
    BraidedCategory.braiding_naturality_right_assoc, whisker_exchange]

/-- The sovereign structure determines `θ`. -/
theorem coevaluationTwisted_injective (θ' : 𝟭 C ≅ 𝟭 C)
    (h : ∀ X : C, coevaluationTwisted θ X = coevaluationTwisted θ' X) (X : C) :
    θ.hom.app X = θ'.hom.app X := by
  have h1 : η_ X (Xᘁ : C) ≫ θ.hom.app X ▷ (Xᘁ : C) = η_ X (Xᘁ : C) ≫ θ'.hom.app X ▷ (Xᘁ : C) := by
    have h2 := congrArg (fun f => f ≫ (β_ X (Xᘁ : C)).inv) (h X)
    simpa [coevaluationTwisted] using h2
  have h3 := congrArg (tensorRightHomEquiv (𝟙_ C) X (Xᘁ : C) X).symm h1
  simp only [tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] at h3
  exact (cancel_epi _).1 h3

/-- The loop of the twisted coevaluation and the evaluation of the right dual is the dimension
with respect to `θ`. -/
theorem coevaluationTwisted_evaluation (X : C) :
    coevaluationTwisted θ X ≫ ε_ X (Xᘁ : C) = ribbonDim θ X := by
  rw [ribbonDim_eq_of_zigzag θ (η_ X (Xᘁ : C)) (ε_ X (Xᘁ : C))
    (ExactPairing.evaluation_coevaluation X (Xᘁ : C))]
  simp only [coevaluationTwisted, Category.assoc, Functor.id_obj,
    BraidedCategory.braiding_naturality_left_assoc]

/-- For a ribbon structure symmetry is symmetry in the pivotal category of that structure. -/
theorem isSymmetricAlgebra_iff_pivotal (hθ : IsRibbon θ) (A : C) [MonObj A] (f : A ⟶ 𝟙_ C) :
    letI := twistPivotal θ hθ.1
    IsSymmetricAlgebra A θ f ↔ pairingMapRight A f = pairingMapPivotal A f := by
  let _ := twistPivotal θ hθ.1
  have h : pairingMapPivotal A f = pairingMapLeft A θ f := by
    simp only [pairingMapPivotal, pairingMapLeft, coevaluationPivotal,
      SymmetricFrobeniusModels.coevaluation_twistPivotal hθ A]
  rw [h]
  exact Iff.rfl

end General

/-- In a symmetric category with trivial twist symmetry is the invariance of the pairing under the
symmetry. -/
theorem isSymmetricAlgebra_refl_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [SymmetricCategory C] (A : C) [FrobeniusObj A] :
    IsSymmetricAlgebra A (Iso.refl (𝟭 C)) ε[A] ↔ IsSymmetricFrobeniusObj A := by
  rw [isSymmetricAlgebra_iff]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.id_obj, id_whiskerRight, Category.id_comp]
  exact ⟨fun h => ⟨h⟩, fun h => h.braiding_mul_counit⟩

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The unit object is symmetric exactly when the twist is the identity there. -/
theorem unit_isSymmetricAlgebra_iff (θ : 𝟭 C ≅ 𝟭 C) :
    IsSymmetricAlgebra (𝟙_ C) θ ε[𝟙_ C] ↔ θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  rw [isSymmetricAlgebra_iff]
  simp only [mul_def, braiding_tensorUnit_left, unitors_equal, Category.assoc,
    ComonObj.instTensorUnit_counit, Category.comp_id, whiskerRight_id]
  simp only [Functor.id_obj, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
    Category.comp_id]
  exact ⟨fun h => (cancel_epi (ρ_ (𝟙_ C)).hom).1 (h.trans (Category.comp_id _).symm),
    fun h => by rw [h, Category.comp_id]⟩

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

/-- The unit object of a ribbon category is a special symmetric Frobenius algebra. -/
theorem unit_isSpecialSymmetricFrobenius {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) :
    IsSpecialSymmetricFrobenius k θ (𝟙_ C) where
  one_counit := ⟨1, one_ne_zero, by simp⟩
  comul_mul := ⟨1, one_ne_zero, by simp [mul_def]⟩
  symmetric := (unit_isSymmetricAlgebra_iff θ).2 hθ.1.app_unit
  isRibbon := hθ

/-- A twist that is not the identity on the unit object makes the unit algebra non-symmetric. -/
theorem not_unit_isSpecialSymmetricFrobenius {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : θ.hom.app (𝟙_ C) ≠ 𝟙 (𝟙_ C)) : ¬ IsSpecialSymmetricFrobenius k θ (𝟙_ C) :=
  fun h => hθ ((unit_isSymmetricAlgebra_iff θ).1 h.symmetric)

/-- A zero object is not special: `ε ∘ η` is zero there. -/
theorem not_isSpecialSymmetricFrobenius_of_id_eq_zero (θ : 𝟭 C ≅ 𝟭 C) (A : C) [FrobeniusObj A]
    (hA : 𝟙 A = 0) (h1 : 𝟙 (𝟙_ C) ≠ 0) : ¬ IsSpecialSymmetricFrobenius k θ A := by
  intro h
  obtain ⟨b, hb, he⟩ := h.one_counit
  have h0 : η[A] = 0 := by rw [← Category.comp_id η[A], hA, comp_zero]
  rw [h0, zero_comp] at he
  exact h1 ((smul_eq_zero.1 he.symm).resolve_left hb)

end Unit

section Frobenius

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The copairing `η ≫ Δ` gives back the comultiplication by multiplying on the left. -/
theorem whiskerLeft_unit_comul (A : C) [FrobeniusObj A] :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = Δ[A] := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← FrobeniusObj.mul_comul',
    ← Category.assoc (A ◁ η[A]), MonObj.mul_one, Iso.inv_hom_id_assoc]

/-- The pairing `μ ≫ ε` and the copairing `η ≫ Δ` satisfy the two zigzag identities. -/
theorem zigzag (A : C) [FrobeniusObj A] :
    (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) = (λ_ A).hom ≫ (ρ_ A).inv ∧
      (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom = 𝟙 A := by
  constructor
  · rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight_assoc,
      ← reassoc_of% FrobeniusObj.mul_comul A, ← Category.assoc (η[A] ▷ A), MonObj.one_mul,
      ComonObj.comul_counit]
  · rw [comp_whiskerRight_assoc, reassoc_of% whiskerLeft_unit_comul A,
      reassoc_of% ComonObj.counit_comul A, Iso.inv_hom_id]

variable [RightRigidCategory C]

/-- The map to the dual, followed by the evaluation, is the pairing. -/
theorem pairingMapRight_evaluation (A : C) [FrobeniusObj A] :
    pairingMapRight A ε[A] ▷ A ≫ ε_ A (Aᘁ : C) = μ[A] ≫ ε[A] := by
  calc _ = 𝟙 _ ⊗≫ A ◁ η_ A (Aᘁ : C) ▷ A ⊗≫
        ((μ[A] ≫ ε[A]) ▷ ((Aᘁ : C) ⊗ A) ≫ 𝟙_ C ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
          simp only [pairingMapRight]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ (μ[A] ≫ ε[A]) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The map to the dual carries the copairing to the coevaluation. -/
theorem unit_comul_pairingMapRight (A : C) [FrobeniusObj A] :
    η[A] ≫ Δ[A] ≫ A ◁ pairingMapRight A ε[A] = η_ A (Aᘁ : C) := by
  calc _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ 𝟙_ C ≫ (A ⊗ A) ◁ η_ A (Aᘁ : C)) ⊗≫
        A ◁ (μ[A] ≫ ε[A]) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
          simp only [pairingMapRight]; monoidal
    _ = η_ A (Aᘁ : C) ⊗≫ ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A])) ▷ (Aᘁ : C) ⊗≫
        𝟙 _ := by
          rw [← whisker_exchange]; monoidal
    _ = _ := by rw [(zigzag A).1]; monoidal

/-- A Frobenius algebra is isomorphic to its dual by the map of its counit. -/
theorem isIso_pairingMapRight (A : C) [FrobeniusObj A] : IsIso (pairingMapRight A ε[A]) := by
  refine ⟨(ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ (η[A] ≫ Δ[A]) ≫ (α_ (Aᘁ : C) A A).inv ≫
    ε_ A (Aᘁ : C) ▷ A ≫ (λ_ A).hom, ?_, ?_⟩
  · calc _ = 𝟙 _ ⊗≫ (pairingMapRight A ε[A] ▷ 𝟙_ C ≫ (Aᘁ : C) ◁ (η[A] ≫ Δ[A])) ⊗≫
          ε_ A (Aᘁ : C) ▷ A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η[A] ≫ Δ[A]) ⊗≫
          (pairingMapRight A ε[A] ▷ A ≫ ε_ A (Aᘁ : C)) ▷ A ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]; monoidal
      _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom := by
            rw [pairingMapRight_evaluation]; monoidal
      _ = 𝟙 A := (zigzag A).2
  · refine Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := A) ?_
    rw [comp_whiskerRight, Category.assoc, pairingMapRight_evaluation, id_whiskerRight,
      Category.id_comp]
    calc _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ (η[A] ≫ Δ[A]) ▷ A ⊗≫
          (ε_ A (Aᘁ : C) ▷ (A ⊗ A) ≫ 𝟙_ C ◁ (μ[A] ≫ ε[A])) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (Aᘁ : C) ◁ ((η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A])) ⊗≫
          ε_ A (Aᘁ : C) := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [(zigzag A).1]; monoidal

variable [BraidedCategory C] {k : Type w} [Field k] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The counit of a special symmetric Frobenius algebra is proportional to the trace of the
multiplication by an element: that trace is `β_A ε`. -/
theorem naturalCounit_eq_smul (A : C) [FrobeniusObj A]
    (h : IsSpecialSymmetricFrobenius k θ A) {d : k} (hd : Δ[A] ≫ μ[A] = d • 𝟙 A) :
    (ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫ (μ[A] ≫ θ.hom.app A) ▷ (Aᘁ : C) ≫
      (β_ A (Aᘁ : C)).hom ≫ ε_ A (Aᘁ : C) = d • ε[A] := by
  calc _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ A ◁ A ◁ pairingMapRight A ε[A] ≫
        (α_ A A (Aᘁ : C)).inv ≫ (μ[A] ≫ θ.hom.app A) ▷ (Aᘁ : C) ≫ (β_ A (Aᘁ : C)).hom ≫
          ε_ A (Aᘁ : C) := by
          simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
            unit_comul_pairingMapRight]
    _ = (ρ_ A).inv ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ μ[A] ▷ A ≫ θ.hom.app A ▷ A ≫
        (β_ A A).hom ≫ pairingMapRight A ε[A] ▷ A ≫ ε_ A (Aᘁ : C) := by
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
          dsimp only [Functor.id_obj]
          rw [BraidedCategory.braiding_naturality_right_assoc, comp_whiskerRight_assoc]
    _ = Δ[A] ≫ μ[A] ≫ ε[A] := by
          rw [pairingMapRight_evaluation,
            app_whiskerRight_comp_braiding_comp_of_symmetric h.isRibbon A ε[A] h.symmetric,
            reassoc_of% whiskerLeft_unit_comul A]
    _ = _ := by rw [← Category.assoc, hd, Linear.smul_comp, Category.id_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The two scalars of a special symmetric Frobenius algebra multiply to its dimension. -/
theorem smul_id_eq_ribbonDim (A : C) [FrobeniusObj A] (h : IsSpecialSymmetricFrobenius k θ A)
    {b d : k} (hb : η[A] ≫ ε[A] = b • 𝟙 (𝟙_ C)) (hd : Δ[A] ≫ μ[A] = d • 𝟙 A) :
    ribbonDim θ A = (d * b) • 𝟙 (𝟙_ C) := by
  rw [ribbonDim_eq_of_zigzag θ (η[A] ≫ Δ[A]) (μ[A] ≫ ε[A]) (zigzag A).1,
    app_whiskerRight_comp_braiding_comp_of_symmetric h.isRibbon A ε[A] h.symmetric,
    Category.assoc, reassoc_of% hd, Linear.smul_comp, Category.id_comp, Linear.comp_smul, hb,
    smul_smul]

/-- An algebra carries the structure of a special symmetric Frobenius algebra in one way only, up
to a non-zero scalar. -/
theorem unique_up_to_scalar (A : C) [M : MonObj A] (F F' : FrobeniusObj A)
    (hF : F.toMonObj = M) (hF' : F'.toMonObj = M)
    (h : @IsSpecialSymmetricFrobenius _ _ _ _ k _ _ _ _ θ A F)
    (h' : @IsSpecialSymmetricFrobenius _ _ _ _ k _ _ _ _ θ A F') :
    ∃ ξ : k, ξ ≠ 0 ∧
      @ComonObj.counit _ _ _ A F'.toComonObj = ξ • @ComonObj.counit _ _ _ A F.toComonObj ∧
      @ComonObj.comul _ _ _ A F'.toComonObj = ξ⁻¹ • @ComonObj.comul _ _ _ A F.toComonObj := by
  subst hF
  obtain ⟨d, hd0, hd⟩ := @IsSpecialSymmetricFrobenius.comul_mul _ _ _ _ k _ _ _ _ θ A F h
  obtain ⟨d', hd0', hd'⟩ := @IsSpecialSymmetricFrobenius.comul_mul _ _ _ _ k _ _ _ _ θ A F' h'
  have e := @naturalCounit_eq_smul _ _ _ _ _ k _ _ _ θ A F h d hd
  have e' := @naturalCounit_eq_smul _ _ _ _ _ k _ _ _ θ A F' h' d' hd'
  rw [hF', e] at e'
  have hε : @ComonObj.counit _ _ _ A F'.toComonObj =
      (d'⁻¹ * d) • @ComonObj.counit _ _ _ A F.toComonObj := by
    rw [← smul_smul, e', smul_smul, inv_mul_cancel₀ hd0', one_smul]
  refine ⟨d'⁻¹ * d, mul_ne_zero (inv_ne_zero hd0') hd0, hε, ?_⟩
  have z := @zigzag _ _ _ A F
  have z' := @zigzag _ _ _ A F'
  have w := @whiskerLeft_unit_comul _ _ _ A F
  have w' := @whiskerLeft_unit_comul _ _ _ A F'
  rw [hF'] at z' w'
  rw [hε] at z'
  have hb : @MonObj.one _ _ _ A F.toMonObj ≫ @ComonObj.comul _ _ _ A F'.toComonObj =
      (d'⁻¹ * d)⁻¹ • (@MonObj.one _ _ _ A F.toMonObj ≫ @ComonObj.comul _ _ _ A F.toComonObj) := by
    refine Pivotal.eq_of_zigzag_eq z.2 ?_
    have z1 := z'.1
    simp only [Linear.comp_smul, MonoidalLinear.whiskerLeft_smul] at z1
    simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, z.1]
    rw [← z1, smul_smul, inv_mul_cancel₀ (mul_ne_zero (inv_ne_zero hd0') hd0), one_smul]
  rw [← w', hb]
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, w]

end Frobenius

section Super

open SwappedPairs Frobenius
open scoped TensorProduct

/-- The pairs with exchanged coordinates as a super vector space: an even and an odd line. -/
def superPairs : SVec.1 :=
  obj

/-- Their Frobenius structure. -/
@[instance_reducible]
noncomputable def superPairsFrobenius : FrobeniusObj superPairs :=
  frobenius

attribute [local instance] superPairsFrobenius

/-- The braiding of two pairs, with its sign on the product of the odd parts. -/
theorem braiding_superPairs_apply (a b : Fin 2 → ℂ) :
    ((β_ superPairs superPairs).hom.hom.hom.hom (a ⊗ₜ[ℂ] b) :
        TensorProduct ℂ (Fin 2 → ℂ) (Fin 2 → ℂ)) =
      (2⁻¹ : ℂ) • (b ⊗ₜ[ℂ] a + b ⊗ₜ[ℂ] (fun l => a (l + 1)) + (fun l => b (l + 1)) ⊗ₜ[ℂ] a -
        (fun l => b (l + 1)) ⊗ₜ[ℂ] (fun l => a (l + 1))) := by
  rw [SVec.braiding_hom]
  simp only [signTwist, signPoly, Linear.smul_comp, Preadditive.sub_comp, Preadditive.add_comp,
    Category.id_comp, Category.assoc]
  rfl

/-- In super vector spaces, with the parity as twist, the pairs with exchanged coordinates are
special symmetric Frobenius, although neither their braiding nor their twist is trivial. -/
theorem superPairs_isSpecialSymmetricFrobenius :
    IsSpecialSymmetricFrobenius ℂ SignAlgebra.oddParityTwist superPairs where
  one_counit := ⟨2, two_ne_zero, Action.Hom.ext (FGModuleCat.hom_ext (LinearMap.ext_ring (by
    change weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) (1 : Fin 2 → ℂ) = (2 : ℂ) • (1 : ℂ)
    simp [weightedForm_apply])))⟩
  comul_mul := ⟨1, one_ne_zero, by rw [one_smul]; exact comul_mul⟩
  symmetric := by
    rw [isSymmetricAlgebra_iff]
    refine Action.Hom.ext (FGModuleCat.hom_ext (TensorProduct.ext' fun (a b : Fin 2 → ℂ) => ?_))
    change (weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) ∘ₗ LinearMap.mul' ℂ (Fin 2 → ℂ) ∘ₗ
        TensorProduct.map (LinearMap.funLeft ℂ ℂ (fun l : Fin 2 => l + 1)) LinearMap.id)
        ((β_ superPairs superPairs).hom.hom.hom.hom (a ⊗ₜ[ℂ] b)) =
      weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) (a * b)
    rw [braiding_superPairs_apply]
    simp only [map_smul, map_sub, map_add, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearMap.mul'_apply, weightedForm_apply]
    simp [Fin.sum_univ_two, LinearMap.funLeft_apply]
    ring
  isRibbon := SignAlgebra.isRibbon_oddParityTwist

/-- With the trivial twist the same algebra is not symmetric: the twist cannot be left out. -/
theorem superPairs_not_isSymmetricAlgebra :
    ¬ IsSymmetricAlgebra superPairs (Iso.refl (𝟭 SVec.1)) ε[superPairs] := by
  intro h
  rw [isSymmetricAlgebra_iff] at h
  have e := congrArg (fun f : superPairs ⊗ superPairs ⟶ 𝟙_ SVec.1 =>
    (f.hom.hom.hom ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) : ℂ)) h
  change (weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ)) ∘ₗ LinearMap.mul' ℂ (Fin 2 → ℂ) ∘ₗ
      TensorProduct.map LinearMap.id LinearMap.id)
      ((β_ superPairs superPairs).hom.hom.hom.hom
        ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))) =
    weightedForm ℂ (fun _ : Fin 2 => (1 : ℂˣ))
      ((Pi.single 0 1 : Fin 2 → ℂ) * Pi.single 0 1) at e
  rw [braiding_superPairs_apply] at e
  simp [map_smul, map_sub, map_add, weightedForm_apply, Fin.sum_univ_two] at e

end Super

section VectorSpaces

open scoped TensorProduct

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A]
  [Coalgebra k A]

variable [FrobeniusAlgebra k A]

/-- Among the Frobenius algebras of finite-dimensional vector spaces the special symmetric ones
are those with `ε 1` a non-zero scalar, `μ (Δ 1)` a non-zero scalar and `ε (a b) = ε (b a)`. -/
theorem fgFrobenius_isSpecialSymmetricFrobenius_iff :
    letI := FGModuleCat.frobeniusObj k A
    IsSpecialSymmetricFrobenius k (Iso.refl (𝟭 (FGModuleCat.{u} k))) (FGModuleCat.of k A) ↔
      (CoalgebraStruct.counit (R := k) (1 : A) ≠ 0) ∧
      (∃ b : k, b ≠ 0 ∧ LinearMap.mul' k A (CoalgebraStruct.comul (1 : A)) = b • (1 : A)) ∧
      ∀ a b : A, (CoalgebraStruct.counit (a * b) : k) = CoalgebraStruct.counit (b * a) := by
  let _ := FGModuleCat.frobeniusObj k A
  constructor
  · rintro ⟨⟨b, hb, h1⟩, ⟨c, hc, h2⟩, h3, -⟩
    refine ⟨?_, ⟨c, hc, ?_⟩, ?_⟩
    · have h : CoalgebraStruct.counit (R := k) (algebraMap k A 1) = b • (1 : k) :=
        congrArg (fun f => f.hom.hom (1 : k)) h1
      rw [map_one, smul_eq_mul, _root_.mul_one] at h
      exact h ▸ hb
    · exact congrArg (fun f => f.hom.hom (1 : A)) h2
    · have h := (isSymmetricAlgebra_iff _ _ _).1 h3
      intro a a'
      simp only [Iso.refl_hom, NatTrans.id_app, id_whiskerRight] at h
      exact congrArg (fun f => f.hom.hom (a' ⊗ₜ[k] a)) h
  · rintro ⟨h1, ⟨c, hc, h2⟩, h3⟩
    refine ⟨⟨CoalgebraStruct.counit (R := k) (1 : A), h1, ?_⟩, ⟨c, hc, ?_⟩, ?_,
      isRibbon_refl_of_symmetric⟩
    · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
      change CoalgebraStruct.counit (R := k) (algebraMap k A 1) =
        CoalgebraStruct.counit (R := k) (1 : A) • (1 : k)
      rw [map_one, smul_eq_mul, _root_.mul_one]
    · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
      change LinearMap.mul' k A (CoalgebraStruct.comul a) = c • a
      rw [FrobeniusAlgebra.mul'_comul_eq_mul_left, h2, mul_smul_comm, _root_.mul_one]
    · rw [isSymmetricAlgebra_iff]
      simp only [Iso.refl_hom, NatTrans.id_app, id_whiskerRight]
      exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun a b => h3 b a))

end VectorSpaces

section Matrices

open Frobenius

/-- The algebra of a finite group with the coefficient of the identity as form is special symmetric
Frobenius over a field in which the order of the group is not zero. -/
theorem groupAlgebra_isSpecialSymmetricFrobenius (k : Type u) [Field k] (G : Type u) [Group G]
    [Fintype G] (hG : (Fintype.card G : k) ≠ 0) :
    letI := groupCoalgebra k G
    haveI : FrobeniusAlgebra k (MonoidAlgebra k G) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
    letI := FGModuleCat.frobeniusObj k (MonoidAlgebra k G)
    IsSpecialSymmetricFrobenius k (Iso.refl (𝟭 (FGModuleCat.{u} k)))
      (FGModuleCat.of k (MonoidAlgebra k G)) := by
  let _ := groupCoalgebra k G
  have : FrobeniusAlgebra k (MonoidAlgebra k G) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine (fgFrobenius_isSpecialSymmetricFrobenius_iff k _).2
    ⟨?_, ⟨_, hG, ?_⟩, fun a b => ?_⟩
  · change groupForm k G 1 ≠ 0
    simp [groupForm_apply, MonoidAlgebra.one_def]
  · rw [mul'_comul_one_groupAlgebra, Nat.cast_smul_eq_nsmul]
  · change groupForm k G (a * b) = groupForm k G (b * a)
    refine MonoidAlgebra.induction_on
      (motive := fun a => groupForm k G (a * b) = groupForm k G (b * a))
      a (fun g => ?_) (fun x y hx hy => ?_) (fun r x hx => ?_)
    · simp [groupForm_apply, MonoidAlgebra.coeff_single_mul_apply,
        MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.of_apply]
    · rw [_root_.add_mul, _root_.mul_add, map_add, map_add, hx, hy]
    · rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hx]

/-- The rational `2 × 2` matrices with the trace form are a special symmetric Frobenius algebra. -/
theorem matrix_isSpecialSymmetricFrobenius :
    @IsSpecialSymmetricFrobenius _ _ _ _ ℚ _ _ _ _ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ)))
      (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (FGModuleCat.matrixFrobenius) := by
  let _ := matrixCoalgebra ℚ (Fin 2)
  have : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine (fgFrobenius_isSpecialSymmetricFrobenius_iff ℚ _).2 ⟨?_, ⟨2, two_ne_zero, ?_⟩, ?_⟩
  · change Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℚ) ≠ 0
    simp
  · have h := mul'_comul_one_matrix (R := ℚ) (Fin 2)
    rw [Fintype.card_fin] at h
    rw [h]; norm_num [two_smul]
  · exact fun a b => Matrix.trace_mul_comm a b

/-- The matrices with the form `a ↦ tr (a u)`, `u = !![1, 1; 0, 1]`, are special, and are not
symmetric. -/
theorem shearMatrix_not_isSpecialSymmetricFrobenius :
    ¬ @IsSpecialSymmetricFrobenius _ _ _ _ ℚ _ _ _ _ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ)))
      (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (FGModuleCat.shearFrobenius) := by
  let _ := twistedMatrixCoalgebra ℚ (Fin 2) (MatrixWitness.shear ℚ)
  have : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  intro h
  have h1 := ((fgFrobenius_isSpecialSymmetricFrobenius_iff ℚ _).1 h).2.2
    (Matrix.single 1 0 1) (Matrix.single 0 0 1)
  change Matrix.trace ((Matrix.single 1 0 1 * Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) *
      !![1, 1; 0, 1]) = Matrix.trace ((Matrix.single 0 0 1 * Matrix.single 1 0 1 :
        Matrix (Fin 2) (Fin 2) ℚ) * !![1, 1; 0, 1]) at h1
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] at h1

/-- The dual numbers with the coefficient of `ε` as form are symmetric and not special. -/
theorem dualNumber_not_isSpecialSymmetricFrobenius :
    ¬ @IsSpecialSymmetricFrobenius _ _ _ _ ℚ _ _ _ _ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ)))
      (FGModuleCat.of ℚ (DualNumber ℚ)) (FGModuleCat.dualNumberFrobenius) := by
  let _ := dualNumberCoalgebra ℚ
  have : FrobeniusAlgebra ℚ (DualNumber ℚ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  intro h
  exact ((fgFrobenius_isSpecialSymmetricFrobenius_iff ℚ _).1 h).1 rfl

/-- The functions on the empty set form a Frobenius algebra with `μ ∘ Δ` the identity and
`ε ∘ η = 0`: it is not special. -/
theorem emptyPi_not_isSpecialSymmetricFrobenius :
    ¬ @IsSpecialSymmetricFrobenius _ _ _ _ ℚ _ _ _ _ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ)))
      (FGModuleCat.of ℚ (Fin 0 → ℚ))
        (FGModuleCat.weightedFrobenius ℚ (fun _ : Fin 0 => (1 : ℚˣ))) := by
  let _ := weightedCoalgebra ℚ (fun _ : Fin 0 => (1 : ℚˣ))
  have : FrobeniusAlgebra ℚ (Fin 0 → ℚ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  intro h
  apply ((fgFrobenius_isSpecialSymmetricFrobenius_iff ℚ _).1 h).1
  rw [Subsingleton.elim (1 : Fin 0 → ℚ) 0, map_zero]

/-- The pairs with the weights `1`, `2` have `ε 1 = 3`, and `μ (Δ 1) = (1, 1/2)` is no scalar: they
are not special. -/
theorem weightedPair_not_isSpecialSymmetricFrobenius :
    ¬ @IsSpecialSymmetricFrobenius _ _ _ _ ℚ _ _ _ _ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ)))
      (FGModuleCat.of ℚ (Fin 2 → ℚ))
        (FGModuleCat.weightedFrobenius ℚ ![(1 : ℚˣ), Units.mk0 2 two_ne_zero]) := by
  let _ := weightedCoalgebra ℚ ![(1 : ℚˣ), Units.mk0 2 two_ne_zero]
  have : FrobeniusAlgebra ℚ (Fin 2 → ℚ) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  intro h
  obtain ⟨c, -, hc⟩ := ((fgFrobenius_isSpecialSymmetricFrobenius_iff ℚ _).1 h).2.1
  change LinearMap.mul' ℚ (Fin 2 → ℚ) (copairingComul ℚ _ _ _ 1) = _ at hc
  rw [mul'_copairingComul_one] at hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [Fin.sum_univ_two] at h0 h1
  norm_num [← h0] at h1

attribute [local instance] FrobeniusObj.instTensorUnit in
/-- With multiplication by `2` in place of a twist the unit algebra of rational vector spaces is
not symmetric. -/
theorem vecUnit_not_isSymmetricAlgebra :
    ¬ IsSymmetricAlgebra (𝟙_ (FGModuleCat.{0} ℚ))
      (smulAut ℚ (FGModuleCat.{0} ℚ) (Units.mk0 2 two_ne_zero)) ε[𝟙_ (FGModuleCat.{0} ℚ)] := by
  intro h
  have h1 : (2 : ℚ) • (1 : ℚ) = 1 :=
    congrArg (fun f => f.hom.hom (1 : ℚ)) ((unit_isSymmetricAlgebra_iff _).1 h)
  norm_num at h1

attribute [local instance] FrobeniusObj.instTensorUnit in
/-- So the unit algebra is not special symmetric Frobenius for multiplication by `2`. -/
theorem vecUnit_not_isSpecialSymmetricFrobenius :
    ¬ @IsSpecialSymmetricFrobenius _ _ _ _ ℚ _ _ _ _
      (smulAut ℚ (FGModuleCat.{0} ℚ) (Units.mk0 2 two_ne_zero)) (𝟙_ (FGModuleCat.{0} ℚ))
      FrobeniusObj.instTensorUnit := fun h => vecUnit_not_isSymmetricAlgebra h.symmetric

attribute [local instance] FrobeniusObj.instTensorUnit in
/-- A twist that is no ribbon structure gives no sovereign structure, so not even the unit algebra
is special symmetric Frobenius for it, although `θ_𝟙` is the identity: the twist `charTwistThree`
of lines graded by `ℤ/3` over the field with seven elements. -/
theorem charTwistThree_not_isSpecialSymmetricFrobenius [Fact (Nat.Prime 7)] :
    ¬ @IsSpecialSymmetricFrobenius _ _ _ _ (ZMod 7) _ _ _ _ Pointed.charTwistThree
      (𝟙_ (Pointed Pointed.bicharThree)) FrobeniusObj.instTensorUnit :=
  fun h => RibbonSanity.not_isRibbon_charTwistThree h.isRibbon

attribute [local instance] FrobeniusObj.instTensorUnit in
/-- Its pairing is symmetric for that twist, as for every twist. -/
theorem charTwistThree_isSymmetricAlgebra :
    IsSymmetricAlgebra (𝟙_ (Pointed Pointed.bicharThree)) Pointed.charTwistThree
      ε[𝟙_ (Pointed Pointed.bicharThree)] :=
  (unit_isSymmetricAlgebra_iff _).2 RibbonSanity.isTwist_charTwistThree.app_unit

end Matrices

end TensorCat.SpecialFrobeniusSanity
