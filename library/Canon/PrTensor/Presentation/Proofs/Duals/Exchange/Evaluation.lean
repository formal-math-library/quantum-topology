import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.FreeComposition
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.Pairs
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.ProductMap
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.Scalars

/-!
# The evaluation exchanges a braided functor with its reverse

Let `F : X ⥤ A` be braided. On a product `X ⊠ A.bop` the evaluation of `A` restricted along
`F ⊠ A.bop` is the composite of the identity restricted along `X ⊠ F` on the second side with
the evaluation of `X`.

## Main results

* `BraidedDualizability.BrTensModel.Duals.exists_evaluation_exchange`
-/

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

universe u

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  regularPairsMonoidal BrDual.regularPairMonoidal bopFunctorBraided

variable {k : Type u} [Field k] {X A W P₁ PA : BrTensCat k}

variable (πX : BrTensCat.Product X X.bop W) (π₁ : BrTensCat.Product X A.bop P₁)
  (πA : BrTensCat.Product A A.bop PA)
  (F : X.carrier ⥤ A.carrier) [F.Braided]
  {H : W.carrier ⥤ P₁.carrier} [H.Braided] {HA : P₁.carrier ⥤ PA.carrier} [HA.Braided]

/-- A square into a tensor product with the unit on the right, followed by the unitor. -/
theorem unit_square_right {C : Type*} [Category C] [MonoidalCategory C] {p q x y : C} {m : p ⟶ q}
    {a : q ⟶ y ⊗ 𝟙_ C} {b : p ⟶ x ⊗ 𝟙_ C} {f : x ⟶ y} (h : m ≫ a = b ≫ (f ⊗ₘ 𝟙 (𝟙_ C))) :
    m ≫ a ≫ (ρ_ y).hom = (b ≫ (ρ_ x).hom) ≫ f := by
  rw [reassoc_of% h, tensorHom_id, rightUnitor_naturality, Category.assoc]

/-- A square into a tensor product with the unit on the left, followed by the unitor. -/
theorem unit_square_left {C : Type*} [Category C] [MonoidalCategory C] {p q x y : C} {m : p ⟶ q}
    {a : q ⟶ 𝟙_ C ⊗ y} {b : p ⟶ 𝟙_ C ⊗ x} {f : x ⟶ y} (h : m ≫ a = b ≫ (𝟙 (𝟙_ C) ⊗ₘ f)) :
    m ≫ a ≫ (λ_ y).hom = (b ≫ (λ_ x).hom) ≫ f := by
  rw [reassoc_of% h, id_tensorHom, leftUnitor_naturality, Category.assoc]

/-- The evaluation on the first inclusion is the identity. -/
noncomputable def evaluationFstIso :
    (Prod.sectL X.carrier (𝟙_ X.bop.carrier) ⋙ πX.functor) ⋙
        (evaluation πX).left ⋙ Center.forget X.carrier ≅ 𝟭 X.carrier :=
  NatIso.ofComponents
    (fun x => (Center.forget X.carrier).mapIso ((evaluationIso πX).app (x, 𝟙_ X.carrier)) ≪≫ ρ_ x)
    fun f => unit_square_right (congrArg Center.Hom.f
      ((evaluationIso πX).hom.naturality (Prod.mkHom f (𝟙 (𝟙_ X.bop.carrier)))))

/-- The evaluation on the second inclusion is the identity. -/
noncomputable def evaluationSndIso :
    (Prod.sectR (𝟙_ X.carrier) X.bop.carrier ⋙ πX.functor : X.carrier ⥤ W.carrier) ⋙
        (evaluation πX).left ⋙ Center.forget X.carrier ≅ 𝟭 X.carrier :=
  NatIso.ofComponents
    (fun x => (Center.forget X.carrier).mapIso ((evaluationIso πX).app (𝟙_ X.carrier, x)) ≪≫ λ_ x)
    fun f => unit_square_left (congrArg Center.Hom.f
      ((evaluationIso πX).hom.naturality (Prod.mkHom (𝟙 (𝟙_ X.carrier)) f)))

/-- The evaluation of `X` after the identity restricted along `X ⊠ F` is the evaluation of `A`
restricted along `F ⊠ A.bop`. -/
theorem exists_evaluation_exchange (hF : IsCocontinuousLinear k F)
    (hH : Canon.IsCocontinuousLinear k H) (hHA : Canon.IsCocontinuousLinear k HA)
    (i : πX.functor ⋙ H ≅ (𝟭 X.carrier).prod (bopFunctor F) ⋙ π₁.functor)
    [NatTrans.IsMonoidal i.hom]
    (iA : π₁.functor ⋙ HA ≅ F.prod (𝟭 A.bop.carrier) ⋙ πA.functor)
    [NatTrans.IsMonoidal iA.hom] :
    Nonempty (CentralAlg.Composite
      (algBack (Objects.restrictTarget (Canon.CentralAlgebra.id (br P₁)) (brFunctor H) hH))
      (evaluation πX)
      (algBack (Objects.restrictSource (alg (evaluation πA)) (brFunctor HA) hHA))) := by
  let ψ : πX.functor ⋙ H ⋙ HA ≅ F.prod (bopFunctor F) ⋙ πA.functor :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i HA ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ iA ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (prodCompRightLeftIso F (bopFunctor F)) πA.functor
  have : NatTrans.IsMonoidal ψ.hom := by dsimp [ψ]; infer_instance
  let K : W.carrier ⥤ Center X.carrier := (evaluation πX).left
  let K' : PA.carrier ⥤ Center A.carrier := (evaluation πA).left
  let _ : K.Monoidal := (inferInstance : (evaluation πX).left.Monoidal)
  let _ : K'.Monoidal := (inferInstance : (evaluation πA).left.Monoidal)
  let R₀ : ModuleCat.{u} k ⥤ Center X.carrier := (evaluation πX).right
  let R₀' : ModuleCat.{u} k ⥤ Center A.carrier := (evaluation πA).right
  let _ : R₀.Monoidal := (inferInstance : (evaluation πX).right.Monoidal)
  let _ : R₀'.Monoidal := (inferInstance : (evaluation πA).right.Monoidal)
  let e : πX.functor ⋙ K ≅ BrDual.regularPair X := evaluationIso πX
  let e' : πA.functor ⋙ K' ≅ BrDual.regularPair A := evaluationIso πA
  have : NatTrans.IsMonoidal e.hom := isMonoidal_evaluationIso πX
  have : NatTrans.IsMonoidal e'.hom := isMonoidal_evaluationIso πA
  obtain ⟨σ, hσm, hσ⟩ := exists_regular_comparison F W.isPrTensor hF
    (isCocontDense_brProduct (π := πX)) (H ⋙ HA)
    ((isCocontinuousLinear_iff.2 hH).comp k (isCocontinuousLinear_iff.2 hHA)) ψ
    K (left_cocontinuous (evaluation πX)) e K' (left_cocontinuous (evaluation πA)) e'
  obtain ⟨ρ, hρm, hρ⟩ := exists_scalar_comparison A.isPrTensor F hF
    R₀' (right_cocontinuous (evaluation πA)) R₀ (right_cocontinuous (evaluation πX))
  let j : X.carrier ⥤ W.carrier := Prod.sectL X.carrier (𝟙_ X.bop.carrier) ⋙ πX.functor
  let ι : X.carrier ⥤ W.carrier := Prod.sectR (𝟙_ X.carrier) X.bop.carrier ⋙ πX.functor
  let i₁ : X.carrier ⥤ P₁.carrier := Prod.sectL X.carrier (𝟙_ A.bop.carrier) ⋙ π₁.functor
  let i₂ : A.carrier ⥤ P₁.carrier := Prod.sectR (𝟙_ X.carrier) A.bop.carrier ⋙ π₁.functor
  let σ₀ : (H ⋙ HA ⋙ K') ⋙ Center.forget A.carrier ≅
      (K ⋙ Center.forget X.carrier) ⋙ F :=
    Functor.isoWhiskerRight (Functor.associator H HA K').symm _ ≪≫ σ
  have hσ₀ : NatTrans.IsMonoidal σ₀.hom := by dsimp [σ₀]; infer_instance
  have hσ' : ∀ w, CrossesAlong F (K'.obj (HA.obj (H.obj w))) (K.obj w) (σ₀.hom.app w) := fun w => by
    have h : σ₀.hom.app w = σ.hom.app w := by
      simp [σ₀]
      exact Category.id_comp _
    rw [h]
    exact hσ w
  exact @nonempty_freeRightComposite k _ W P₁ PA (BrTensCat.vect k) H _ HA _ (evaluation πX)
    (evaluation πA) hH hHA F (inferInstance : F.Monoidal) hF σ₀ hσ₀ hσ' ρ hρm hρ
    j (inferInstance : (Prod.sectL X.carrier (𝟙_ X.bop.carrier) ⋙ πX.functor).Monoidal)
    ι (inferInstance : (Prod.sectR (𝟙_ X.carrier) X.bop.carrier ⋙ πX.functor).Monoidal)
    πX.functor (isCocontDense_brProduct (π := πX))
    (fun x => ⟨((PrTensorLemmas.prodSectIso πX.functor).app x).symm ≪≫ β_ _ _⟩)
    i₁ (inferInstance : (Prod.sectL X.carrier (𝟙_ A.bop.carrier) ⋙ π₁.functor).Monoidal)
    i₂ (inferInstance : (Prod.sectR (𝟙_ X.carrier) A.bop.carrier ⋙ π₁.functor).Monoidal)
    (isCocontinuousLinear_iff.2 (Objects.isCocontinuousLinear_inSnd π₁))
    (isCocontDense_sections_swap (C := X.carrier) (D := A.bop.carrier) (T := π₁.functor)
      (isCocontDense_brProduct (π := π₁)))
    (inFstSquare i ≪≫ Functor.leftUnitor _) (inSndSquare i)
    (evaluationFstIso πX) (evaluationSndIso πX)
    (Functor.isoWhiskerRight (inSndSquare iA ≪≫ Functor.leftUnitor _) _ ≪≫ evaluationSndIso πA)

end BraidedDualizability.BrTensModel.Duals
