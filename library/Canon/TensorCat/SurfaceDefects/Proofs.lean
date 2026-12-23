import Canon.Lemmas.TensorCat.SphericalFusionCenter
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.Lemmas.TensorCat.WittGroup.ClassGroup
import Canon.TensorCat.SurfaceDefects.Statements
import Canon.TensorCat.WittTheorems.Proofs.DrinfeldCentre

/-!
# Proof of the Witt-class criterion for surface defects

A Lagrangian algebra in the product of `C` and the reverse of `D` is the same as a presentation of
the product as a Drinfeld centre, which is the Witt relation; for positive dimensions the fusion
category so found is spherical.

## Main results

* `TensorCat.exists_isLagrangianAlgebra_iff_isWittRelated_proved`.
-/

universe u₁ u₂ u₃

open CategoryTheory MonoidalCategory

namespace TensorCat

attribute [local instance] matCompletionLinear

/-- **The Witt-class criterion for surface defects.**

Route: the source models a defect by a braided equivalence of `C ⊠ D^rev` with a Drinfeld centre, so
that its criterion is the Witt relation itself; here a defect is, by folding, a Lagrangian algebra
in the product, and the two descriptions are compared.  The product is Deligne's completion
`DeligneProduct ℂ C D^rev` (`TensorCat.DeligneProduct.isDeligneProduct_box`).  It is non-degenerate
(`TensorCat.hasTrivialMugerCenter_of_isDeligneProduct`), so a Lagrangian algebra is the same as a
presentation as a Drinfeld centre (Davydov–Müger–Nikshych–Ostrik, Corollary 4.1 and Proposition 4.4;
`TensorCat.exists_isBraidedEquivalent_drinfeldCenter_iff_exists_isLagrangianAlgebra_proved`), and
products are unique up to braided equivalence (`TensorCat.IsDeligneProduct.isBraidedEquivalent`), so
this is the Witt relation.  For positive dimensions the product ribbon structure is positive, hence
trivial on a Lagrangian algebra, whose modules are then spherical
(`TensorCat.IsPositiveTwist.exists_isSphericalFusion_drinfeldCenter`).
-/
theorem exists_isLagrangianAlgebra_iff_isWittRelated_proved
    (C : Type u₁) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θC : 𝟭 C ≅ 𝟭 C) (hC : IsModular ℂ θC)
    (D : Type u₂) [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] (θD : 𝟭 D ≅ 𝟭 D) (hD : IsModular ℂ θD) :
    (∃ (P : Type (max u₁ u₂ 1)) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion ℂ P) (T : C × D ⥤ P)
      (_ : T.Monoidal),
      IsDeligneProduct ℂ T ∧ (letI := reverseBraidedCategory D; IsProdBraided T)) ∧
    ∀ (P : Type u₃) [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
      [BraidedCategory P] [IsFusion ℂ P] (T : C × D ⥤ P) [T.Monoidal],
      IsDeligneProduct ℂ T → (letI := reverseBraidedCategory D; IsProdBraided T) →
        ((∃ (L : P) (_ : MonObj L), IsLagrangianAlgebra ℂ L) ↔ IsWittRelated ℂ C D) ∧
        ((∀ X : C, Simple X → ribbonScalarDim ℂ θC X = (FPdim X : ℂ)) →
          (∀ X : D, Simple X → ribbonScalarDim ℂ θD X = (FPdim X : ℂ)) →
          ((∃ (L : P) (_ : MonObj L), IsLagrangianAlgebra ℂ L) ↔
            ∃ (A : Type 1) (_ : Category.{0} A) (_ : Preadditive A) (_ : Linear ℂ A)
              (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear ℂ A)
              (_ : RightRigidCategory A) (_ : PivotalCategoryB A)
              (_ : Preadditive (DrinfeldCenter A)) (_ : Linear ℂ (DrinfeldCenter A)),
              IsSphericalFusion ℂ A ∧ DrinfeldCenter.IsInherited ℂ A ∧
                IsBraidedEquivalent ℂ P (DrinfeldCenter A))) := by
  have hFC : IsFusion ℂ C := hC.1.1
  have hFD : IsFusion ℂ D := hD.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  have hMC : HasTrivialMugerCenter C :=
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θC hC.1
      fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X).mp hC).2
  have hMD : HasTrivialMugerCenter D :=
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ θD hD.1
      fun X _ => IsLocallyFinite.bijective_algebraMap_end ℂ X).mp hD).2
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have := IsLocallyFinite.hasFiniteBiproducts ℂ D
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (RevBraided D)
  have hT₀ := DeligneProduct.isDeligneProduct_box ℂ C (RevBraided D)
  have hb₀ := DeligneProduct.isProdBraided_box ℂ C (RevBraided D)
  let _ : (DeligneProduct.box ℂ C (RevBraided D)).Monoidal :=
    DeligneProduct.boxMonoidal ℂ C (RevBraided D)
  have hF₀ : IsFusion ℂ (DeligneProduct ℂ C (RevBraided D)) := hT₀.isFusion
  refine ⟨⟨DeligneProduct ℂ C (RevBraided D), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hF₀, DeligneProduct.box ℂ C (RevBraided D),
    DeligneProduct.boxMonoidal ℂ C (RevBraided D), hT₀, hb₀⟩, ?_⟩
  intro P _ _ _ _ _ _ T hTm hT hb
  let T' : C × RevBraided D ⥤ P := T
  let _ : T'.Monoidal := hTm
  have hT' : IsDeligneProduct ℂ T' := hT
  have hb' : IsProdBraided T' := hb
  let _ : RightRigidCategory P := (IsMultitensor.rigidCategory ℂ P).toRightRigidCategory
  have hMP : HasTrivialMugerCenter P := hasTrivialMugerCenter_of_isDeligneProduct hT' hb' hMC
    (RevBraided.hasTrivialMugerCenter_iff.2 hMD)
  have hiff : IsFusionCenter ℂ P ↔ ∃ (L : P) (_ : MonObj L), IsLagrangianAlgebra ℂ L :=
    (exists_isBraidedEquivalent_drinfeldCenter_iff_exists_isLagrangianAlgebra_proved ℂ P).trans
      (and_iff_right hMP)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := P)
  refine ⟨hiff.symm.trans ⟨fun ⟨A, a, p, l, m, mp, ml, hA, hE⟩ => ?_, ?_⟩, fun hdC hdD => ?_⟩
  · have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DeligneProduct ℂ C (RevBraided D))
    exact ⟨hFC, hFD, hMC, hMD, DeligneProduct ℂ C (RevBraided D), inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, DeligneProduct.box ℂ C (RevBraided D),
      DeligneProduct.boxMonoidal ℂ C (RevBraided D), hT₀, hb₀, A, a, p, l, m, mp, ml, hA,
      (hT₀.isBraidedEquivalent hb₀ hT' hb').trans hE⟩
  · rintro ⟨-, -, -, -, Q, _, _, _, _, _, S, hSm, hS, hSb, A, _, _, _, _, _, _, hA, hE⟩
    let S' : C × RevBraided D ⥤ Q := S
    let _ : S'.Monoidal := hSm
    have hS' : IsDeligneProduct ℂ S' := hS
    have hQ : IsFusion ℂ Q := hS'.isFusion
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Q)
    exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hA, (hT'.isBraidedEquivalent hb' hS' hSb).trans hE⟩
  have hpC : IsPositiveTwist (RingHom.id ℂ) θC := (isPositiveTwist_iff_forall_simple _ θC).2
    ⟨hC.1, fun X hX => ⟨FPdim X, lt_of_lt_of_le one_pos
      (FrobeniusPerron.one_le_FPdim ℂ X (Simple.not_isZero X)), hdC X hX⟩⟩
  have hpD : IsPositiveTwist (RingHom.id ℂ) θD := (isPositiveTwist_iff_forall_simple _ θD).2
    ⟨hD.1, fun X hX => ⟨FPdim X, lt_of_lt_of_le one_pos
      (FrobeniusPerron.one_le_FPdim ℂ X (Simple.not_isZero X)), hdD X hX⟩⟩
  obtain ⟨θP, hθP⟩ := hT'.exists_isProdTwist θC (RevBraided.twist θD)
  have hpP := hθP.isPositiveTwist hT' hb' hpC
    ((RevBraided.isPositiveTwist_twist_iff (RingHom.id ℂ)).2 hpD)
  refine ⟨fun ⟨L, _, hL⟩ => hpP.exists_isSphericalFusion_drinfeldCenter hMP hL,
    fun ⟨A, a, p, l, m, mp, ml, _, _, pA, lA, hA, hI, hE⟩ => hiff.1 ?_⟩
  obtain rfl := hI.preadditive_eq
  obtain rfl := hI.linear_eq
  exact ⟨A, a, p, l, m, mp, ml, hA.toIsFusion, hE⟩

end TensorCat
