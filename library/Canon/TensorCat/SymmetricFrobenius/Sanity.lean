import Canon.TensorCat.SymmetricFrobenius
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Canon.Lemmas.ComplementaryLemmas.FrobeniusDimension
import Canon.Lemmas.TensorCat.SwappedPairs

/-!
# Tests for Δ-separable symmetric Frobenius algebras in pivotal categories

For the pivotal structure of a ribbon structure the notion is Δ-separability with the symmetry of
the braided setting.  In vector spaces the pairs are an example; the matrices with the trace are
symmetric and not Δ-separable, and with a twisted trace Δ-separable and not symmetric.  The
composite of unit and counit is the dimension, which can be zero.
-/

namespace TensorCat.SymmetricFrobeniusSanity

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj SymmetricFrobeniusModels Frobenius

/-- For the pivotal structure of a ribbon structure, symmetry is that of the braided setting. -/
theorem isDeltaSeparableSymmetric_twistPivotal_iff {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) (A : C) [FrobeniusObj A] :
    letI := twistPivotal θ hθ.1
    IsDeltaSeparableSymmetric A ↔ Δ[A] ≫ μ[A] = 𝟙 A ∧ IsSymmetricAlgebra A θ ε[A] := by
  let _ := twistPivotal θ hθ.1
  have h : pairingMapPivotal A ε[A] = pairingMapLeft A θ ε[A] := by
    simp only [pairingMapPivotal, pairingMapLeft, coevaluationPivotal,
      coevaluation_twistPivotal hθ A]
  exact ⟨fun hA => ⟨hA.1, hA.2.trans h⟩, fun hA => ⟨hA.1, hA.2.trans h.symm⟩⟩

/-- The pivotal structure of finite-dimensional rational vector spaces. -/
@[instance_reducible]
noncomputable def vecPivotal : PivotalCategoryB (FGModuleCat.{0} ℚ) :=
  twistPivotal (Iso.refl _) (isRibbon_refl_of_symmetric (C := FGModuleCat.{0} ℚ)).1

attribute [local instance] vecPivotal

/-- The pairs are Δ-separable symmetric. -/
theorem pairs_isDeltaSeparableSymmetric :
    @IsDeltaSeparableSymmetric _ _ _ _ vecPivotal (FGModuleCat.of ℚ (Fin 2 → ℚ)) pairs :=
  let _ := pairs
  (isDeltaSeparableSymmetric_twistPivotal_iff isRibbon_refl_of_symmetric _).2
    pairs_comul_mul_symmetric

/-- The matrices with the trace are not Δ-separable. -/
theorem matrices_not_isDeltaSeparableSymmetric :
    ¬ @IsDeltaSeparableSymmetric _ _ _ _ vecPivotal
      (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) FGModuleCat.matrixFrobenius :=
  let _ := FGModuleCat.matrixFrobenius
  fun h => matrices_not_comul_mul
    ((isDeltaSeparableSymmetric_twistPivotal_iff isRibbon_refl_of_symmetric _).1 h).1

/-- The twisted matrices are not symmetric. -/
theorem twistedMatrices_not_isDeltaSeparableSymmetric :
    ¬ @IsDeltaSeparableSymmetric _ _ _ _ vecPivotal
      (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)) twistedMatrices :=
  let _ := twistedMatrices
  fun h => twistedMatrices_not_symmetric
    ((isDeltaSeparableSymmetric_twistPivotal_iff isRibbon_refl_of_symmetric _).1 h).2

/-- The pairs of bits are Δ-separable symmetric although `η ≫ ε = 0`: the algebra need not be
special. -/
theorem bitPairs_isDeltaSeparableSymmetric :
    letI := FGModuleCat.weightedFrobenius (ZMod 2) fun _ : Fin 2 => 1
    letI := twistPivotal (Iso.refl _)
      (isRibbon_refl_of_symmetric (C := FGModuleCat.{0} (ZMod 2))).1
    η[FGModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)] ≫ ε[_] = 0 ∧
      IsDeltaSeparableSymmetric (FGModuleCat.of (ZMod 2) (Fin 2 → ZMod 2)) := by
  let _ := weightedCoalgebra (ZMod 2) fun _ : Fin 2 => (1 : (ZMod 2)ˣ)
  have : FrobeniusAlgebra (ZMod 2) (Fin 2 → ZMod 2) := FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  let _ := FGModuleCat.weightedFrobenius (ZMod 2) fun _ : Fin 2 => 1
  refine ⟨?_, (isDeltaSeparableSymmetric_twistPivotal_iff isRibbon_refl_of_symmetric _).2 ⟨?_, ?_⟩⟩
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
    change weightedForm (ZMod 2) (fun _ : Fin 2 => (1 : (ZMod 2)ˣ))
      (algebraMap (ZMod 2) (Fin 2 → ZMod 2) a) = 0
    simp [weightedForm, Fin.sum_univ_two, CharTwo.add_self_eq_zero]
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
    have h : LinearMap.mul' (ZMod 2) (Fin 2 → ZMod 2)
        ((weightedCoalgebra (ZMod 2) fun _ : Fin 2 => (1 : (ZMod 2)ˣ)).comul 1) = 1 := by
      refine (mul'_copairingComul_one ..).trans ?_
      ext i
      fin_cases i <;> simp [Fin.sum_univ_two]
    exact (FrobeniusAlgebra.mul'_comul_eq_mul_left a).trans ((congrArg (a * ·) h).trans (mul_one a))
  · rw [isSymmetricAlgebra_iff_pairing]
    simp only [Iso.refl_hom, NatTrans.id_app, id_whiskerRight]
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_))
    exact congrArg (weightedForm (ZMod 2) fun _ : Fin 2 => (1 : (ZMod 2)ˣ)) (mul_comm b a)

/-- Unit followed by counit is the dimension of a Δ-separable symmetric algebra. -/
theorem one_counit_eq_dim {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] {A : C} [FrobeniusObj A]
    (h : IsDeltaSeparableSymmetric A) : η[A] ≫ ε[A] = PivotalCategoryB.dim A := by
  have hz : A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      ← reassoc_of% (FrobeniusObj.mul_comul' A), MonObj.mul_one_assoc, ComonObj.counit_comul]
  have he : pairingMapRight A ε[A] ▷ A ≫ ε_ A (Aᘁ : C) = μ[A] ≫ ε[A] := by
    calc _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A) ⊗≫
            ((μ[A] ≫ ε[A]) ▷ ((Aᘁ : C) ⊗ A) ≫ 𝟙_ C ◁ ε_ A (Aᘁ : C)) ⊗≫ 𝟙 _ := by
          simp only [pairingMapRight]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (η_ A (Aᘁ : C) ▷ A ⊗≫ A ◁ ε_ A (Aᘁ : C)) ⊗≫ (μ[A] ≫ ε[A]) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hc : (η[A] ≫ Δ[A]) ≫ pairingMapPivotal A ε[A] ▷ A = coevaluationPivotal A := by
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (η[A] ≫ Δ[A]) ≫ coevaluationPivotal A ▷ (A ⊗ A)) ⊗≫
            (Aᘁ : C) ◁ (μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by
          simp only [pairingMapPivotal]; monoidal
      _ = 𝟙 _ ⊗≫ coevaluationPivotal A ⊗≫
            (Aᘁ : C) ◁ (A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [hz]; monoidal
  have hd : PivotalCategoryB.dim A = coevaluationPivotal A ≫ ε_ A (Aᘁ : C) := by
    simp [PivotalCategoryB.dim, PivotalCategoryB.leftTrace, coevaluationPivotal]
  rw [hd, ← hc, ← h.symmetric, Category.assoc, he, Category.assoc, reassoc_of% h.comul_mul]

end TensorCat.SymmetricFrobeniusSanity
