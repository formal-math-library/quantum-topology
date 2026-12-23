import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.StatementNotions.LyubashenkoRepresentation.Proofs.CycleOperators
import Canon.StatementNotions.LyubashenkoRepresentation.Proofs.TailCopairing

/-!
# Lyubashenko's operators on the points of a power of the coend

The forms on a power `F^{⊗n}` of the coend are its points, through the nested coproducts of the
integral.  An operator in one position acting on the forms becomes the same operator in the opposite
position acting on the points, and the twist of the strands up to one position becomes the twist of
the strands from the opposite position on.

## Main definitions

* `StatementNotions.DGGPR.projCongr`: the projective groups of isomorphic spaces.

## Main results

* `StatementNotions.DGGPR.exists_formsEquivPoints`: the forms and the points, with the operators.
-/

open CategoryTheory hiding tensorPow
open MonoidalCategory BraidRep

noncomputable section

universe v u

namespace StatementNotions.DGGPR

section Conjugation

variable {k W W' : Type*} [Field k] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

/-- The automorphism groups of isomorphic spaces. -/
def autCongr (κ : W ≃ₗ[k] W') : (W ≃ₗ[k] W) ≃* (W' ≃ₗ[k] W') where
  toFun B := (κ.symm.trans B).trans κ
  invFun B := (κ.trans B).trans κ.symm
  left_inv B := by ext; simp
  right_inv B := by ext; simp
  map_mul' A B := by ext; simp

/-- The projective groups of isomorphic spaces. -/
def projCongr (κ : W ≃ₗ[k] W') :
    LinearEquiv.ProjGenLinGroup k W ≃* LinearEquiv.ProjGenLinGroup k W' :=
  QuotientGroup.congr _ _ (autCongr κ) (by
    ext y
    rw [Subgroup.mem_map, Subgroup.mem_center_iff]
    refine ⟨?_, fun h => ⟨(autCongr κ).symm y, Subgroup.mem_center_iff.2 fun g =>
      (autCongr κ).injective ?_, by simp⟩⟩
    · rintro ⟨x, hx, rfl⟩ g
      simpa using congrArg (autCongr κ) (Subgroup.mem_center_iff.1 hx ((autCongr κ).symm g))
    · simpa using h (autCongr κ g))

end Conjugation

section Bend

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X Y : C} [ExactPairing X Y]

/-- An automorphism of the forms is its adjoint on the points. -/
theorem projCongr_formsEquivPoints {A : X ≅ X} {B : Y ≅ Y}
    (h : η_ X Y ≫ A.hom ▷ Y = η_ X Y ≫ X ◁ B.hom) :
    (projCongr (formsEquivPoints k X Y)
      (QuotientGroup.mk (Linear.homCongr k A (Iso.refl (𝟙_ C)))))⁻¹ =
      QuotientGroup.mk (Linear.homCongr k (Iso.refl (𝟙_ C)) B) := by
  refine congrArg QuotientGroup.mk (LinearEquiv.ext fun v => ?_ :
    (autCongr (formsEquivPoints k X Y) (Linear.homCongr k A (Iso.refl (𝟙_ C))))⁻¹ = _)
  obtain ⟨x, rfl⟩ := (formsEquivPoints k X Y).surjective v
  change formsEquivPoints k X Y ((Linear.homCongr k A (Iso.refl (𝟙_ C))).symm
    ((formsEquivPoints k X Y).symm (formsEquivPoints k X Y x))) = _
  rw [LinearEquiv.symm_apply_apply, Linear.homCongr_symm_apply, Linear.homCongr_apply]
  change η_ X Y ≫ ((A.hom ≫ x ≫ 𝟙 _) ▷ Y) ≫ (λ_ Y).hom =
    (𝟙 _ ≫ η_ X Y ≫ x ▷ Y ≫ (λ_ Y).hom) ≫ B.hom
  rw [Category.comp_id, comp_whiskerRight_assoc, reassoc_of% h, whisker_exchange_assoc]
  simp

end Bend

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {w : F ⊗ F ⟶ 𝟙_ C} {Δ : F ⟶ F ⊗ F} {Λ : 𝟙_ C ⟶ F}
  {T S : F ≅ F} {J : F ⊗ F ≅ F ⊗ F}

/-- **The forms on a power of the coend are its points**, the operators of the handles on the forms
being the inverses of Lyubashenko's operators for the cycles on the points. -/
theorem exists_formsEquivPoints (hC : TensorCat.IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C))
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) {c : k}
    (hop : Lyubashenko.IsHandleOperators θ i w Δ (c • Λ) T S J) (g : ℕ) :
    ∃ (κ : (tensorPow F (g + 1) ⟶ 𝟙_ C) ≃ₗ[k] (𝟙_ C ⟶ tensorPow F (g + 1)))
      (A B D E : Fin (g + 1) → (tensorPow F (g + 1) ≅ tensorPow F (g + 1))),
      IsCycleOperators θ hF Λ A B D E ∧ A 0 = D 0 ∧
      (∀ j, (projCongr κ (QuotientGroup.mk
          (Linear.homCongr k (atPair J g j) (Iso.refl (𝟙_ C)))))⁻¹ =
        QuotientGroup.mk (Linear.homCongr k (Iso.refl (𝟙_ C)) (A j.succ))) ∧
      ∀ j, (projCongr κ (QuotientGroup.mk (Linear.homCongr k
            (atFactor (S ≪≫ T ≪≫ S.symm) (g + 1) j) (Iso.refl (𝟙_ C)))))⁻¹ =
          QuotientGroup.mk (Linear.homCongr k (Iso.refl (𝟙_ C)) (B j)) ∧
        (projCongr κ (QuotientGroup.mk
            (Linear.homCongr k (atFactor T (g + 1) j) (Iso.refl (𝟙_ C)))))⁻¹ =
          QuotientGroup.mk (Linear.homCongr k (Iso.refl (𝟙_ C)) (D j)) ∧
        (projCongr κ (Lyubashenko.MappingClass.atFactorHom k F (g + 1)
            (Lyubashenko.MappingClass.tower (Lyubashenko.MappingClass.prefixAt
              (Lyubashenko.MappingClass.hasStrandTwists_of_isDualCoend hF θ)) (j + 1) (g + 1))))⁻¹ =
          QuotientGroup.mk (Linear.homCongr k (Iso.refl (𝟙_ C)) (E j)) := by
  obtain ⟨P, hP, hT, hB, hJ⟩ := exists_handleCopairing hC h1 hop
  obtain ⟨Q, hQ⟩ := exists_exactPairing_powCopairing (F := F) (g + 1)
  obtain ⟨R, hR, hop'⟩ := exists_isCycleOperators hC h1 hF hop g
  rw [hP] at hQ
  refine ⟨formsEquivPoints k _ _, _, _, _, _, hop',
    congrArg (atFactor T (g + 1)) (Fin.rev_zero g).symm, fun j => projCongr_formsEquivPoints ?_,
    fun j => ⟨projCongr_formsEquivPoints ?_, projCongr_formsEquivPoints ?_,
      projCongr_formsEquivPoints ?_⟩⟩
  · rw [hQ]
    exact powCopairing_comp_atPair hJ _ j
  · rw [hQ]
    exact powCopairing_comp_atFactor hB _ j
  · rw [hQ]
    exact powCopairing_comp_atFactor hT _ j
  · have hΔ : ∀ X : C, i X ≫ Δ = TensorCat.coendComulLeg X ≫ (i X ⊗ₘ i X) := fun X => by
      simpa using hop.isCoendComul.2 X
    have H := Lyubashenko.MappingClass.hasStrandTwists_of_isDualCoend hF θ
    have h := midCopairing_comp_tower H hΔ hop.isRibbon (c • Λ)
      (fun m => tailTwist_eq H hop.isRibbon (hF := hF) hop.comp_T (hR (tensorPow F m))) (g + 1) j
    rw [← powCopairing_comp_nestingIso, Category.assoc, Category.assoc, ← whisker_exchange] at h
    rw [hQ]
    change _ ≫ ((Lyubashenko.MappingClass.nestingIso F (g + 1)).hom ≫ _ ≫
      (Lyubashenko.MappingClass.nestingIso F (g + 1)).inv) ▷ _ = _
    rw [comp_whiskerRight, comp_whiskerRight, reassoc_of% h, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.comp_id]

end StatementNotions.DGGPR

end
