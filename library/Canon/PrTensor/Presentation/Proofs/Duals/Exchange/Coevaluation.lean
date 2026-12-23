import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.Evaluation
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.FreeCompositionLeft

/-!
# The coevaluation exchanges a braided functor with its reverse

Let `F : X ⥤ A` be braided. On a product `X.bop ⊠ A` the coevaluation of `A` restricted along
`F ⊠ A` is the composite of the coevaluation of `X` with the identity restricted along
`X.bop ⊠ F` on the first side.

## Main results

* `BraidedDualizability.BrTensModel.Duals.exists_coevaluation_exchange`
-/

open CategoryTheory MonoidalCategory PrTensor
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

universe u

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  regularPairsMonoidal BrDual.regularPairMonoidal bopFunctorBraided

variable {k : Type u} [Field k] {X A Q Q₁ QA : BrTensCat k}
  (ρX : BrTensCat.Product X.bop X Q) (ρ₁ : BrTensCat.Product X.bop A Q₁)
  (ρA : BrTensCat.Product A.bop A QA)
  (F : X.carrier ⥤ A.carrier) [F.Braided]
  {G : Q.carrier ⥤ Q₁.carrier} [G.Braided] {GA : Q₁.carrier ⥤ QA.carrier} [GA.Braided]

/-- The coevaluation on the first inclusion is the identity. -/
noncomputable def coevaluationFstIso :
    (Prod.sectL X.carrier (𝟙_ X.carrier) ⋙ ρX.functor : X.carrier ⥤ Q.carrier) ⋙
        (coevaluation ρX).right ⋙ Center.forget X.carrier ≅ 𝟭 X.carrier :=
  NatIso.ofComponents
    (fun x => (Center.forget X.carrier).mapIso ((coevaluationIso ρX).app (x, 𝟙_ X.carrier)) ≪≫ ρ_ x)
    fun f => unit_square_right (congrArg Center.Hom.f
      ((coevaluationIso ρX).hom.naturality (Prod.mkHom f (𝟙 (𝟙_ X.bop.carrier)))))

/-- The coevaluation on the second inclusion is the identity. -/
noncomputable def coevaluationSndIso :
    (Prod.sectR (𝟙_ X.carrier) X.carrier ⋙ ρX.functor : X.carrier ⥤ Q.carrier) ⋙
        (coevaluation ρX).right ⋙ Center.forget X.carrier ≅ 𝟭 X.carrier :=
  NatIso.ofComponents
    (fun x => (Center.forget X.carrier).mapIso ((coevaluationIso ρX).app (𝟙_ X.carrier, x)) ≪≫ λ_ x)
    fun f => unit_square_left (congrArg Center.Hom.f
      ((coevaluationIso ρX).hom.naturality (Prod.mkHom (𝟙 (𝟙_ X.carrier)) f)))

/-- The coevaluation of `X` followed by the identity restricted along `X.bop ⊠ F` is the
coevaluation of `A` restricted along `F ⊠ A`. -/
theorem exists_coevaluation_exchange (hF : IsCocontinuousLinear k F)
    (hG : Canon.IsCocontinuousLinear k G) (hGA : Canon.IsCocontinuousLinear k GA)
    (i : ρX.functor ⋙ G ≅ (𝟭 X.bop.carrier).prod F ⋙ ρ₁.functor)
    [NatTrans.IsMonoidal i.hom]
    (iA : ρ₁.functor ⋙ GA ≅ (bopFunctor F).prod (𝟭 A.carrier) ⋙ ρA.functor)
    [NatTrans.IsMonoidal iA.hom] :
    Nonempty (CentralAlg.Composite (coevaluation ρX)
      (algBack (Objects.restrictSource (Canon.CentralAlgebra.id (br Q₁)) (brFunctor G) hG))
      (algBack (Objects.restrictTarget (alg (coevaluation ρA)) (brFunctor GA) hGA))) := by
  let ψ₀ : ρX.functor ⋙ G ⋙ GA ≅ (bopFunctor F).prod F ⋙ ρA.functor :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i GA ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ iA ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (prodCompRightLeftIso (bopFunctor F) F) ρA.functor
  have hψ₀ : NatTrans.IsMonoidal ψ₀.hom := by dsimp [ψ₀]; infer_instance
  let U : X.carrier × X.bop.carrier ⥤ Q.carrier := ρX.functor
  let U' : A.carrier × A.bop.carrier ⥤ QA.carrier := ρA.functor
  let _ : U.Monoidal := (inferInstance : ρX.functor.Monoidal)
  let _ : U'.Monoidal := (inferInstance : ρA.functor.Monoidal)
  let ψ : U ⋙ G ⋙ GA ≅ F.prod (bopFunctor F) ⋙ U' := ψ₀
  have : NatTrans.IsMonoidal ψ.hom := hψ₀
  let K : Q.carrier ⥤ Center X.carrier := (coevaluation ρX).right
  let K' : QA.carrier ⥤ Center A.carrier := (coevaluation ρA).right
  let _ : K.Monoidal := (inferInstance : (coevaluation ρX).right.Monoidal)
  let _ : K'.Monoidal := (inferInstance : (coevaluation ρA).right.Monoidal)
  let R₀ : ModuleCat.{u} k ⥤ Center X.carrier := (coevaluation ρX).left
  let R₀' : ModuleCat.{u} k ⥤ Center A.carrier := (coevaluation ρA).left
  let _ : R₀.Monoidal := (inferInstance : (coevaluation ρX).left.Monoidal)
  let _ : R₀'.Monoidal := (inferInstance : (coevaluation ρA).left.Monoidal)
  let e : U ⋙ K ≅ BrDual.regularPair X := coevaluationIso ρX
  let e' : U' ⋙ K' ≅ BrDual.regularPair A := coevaluationIso ρA
  have : NatTrans.IsMonoidal e.hom := isMonoidal_coevaluationIso ρX
  have : NatTrans.IsMonoidal e'.hom := isMonoidal_coevaluationIso ρA
  have hU : TensDual.IsCocontDense k U := isCocontDense_brProduct (π := ρX)
  obtain ⟨σ, hσm, hσ⟩ := exists_regular_comparison F Q.isPrTensor hF hU (G ⋙ GA)
    ((isCocontinuousLinear_iff.2 hG).comp k (isCocontinuousLinear_iff.2 hGA)) ψ
    K (right_cocontinuous (coevaluation ρX)) e K' (right_cocontinuous (coevaluation ρA)) e'
  obtain ⟨r, hrm, hr⟩ := exists_scalar_comparison A.isPrTensor F hF
    R₀' (left_cocontinuous (coevaluation ρA)) R₀ (left_cocontinuous (coevaluation ρX))
  let j : X.carrier ⥤ Q.carrier := Prod.sectL X.carrier (𝟙_ X.carrier) ⋙ ρX.functor
  let ι : X.carrier ⥤ Q.carrier := Prod.sectR (𝟙_ X.carrier) X.carrier ⋙ ρX.functor
  let i₁ : X.carrier ⥤ Q₁.carrier := Prod.sectL X.bop.carrier (𝟙_ A.carrier) ⋙ ρ₁.functor
  let i₂ : A.carrier ⥤ Q₁.carrier := Prod.sectR (𝟙_ X.bop.carrier) A.carrier ⋙ ρ₁.functor
  let σ₀ : (G ⋙ GA ⋙ K') ⋙ Center.forget A.carrier ≅
      (K ⋙ Center.forget X.carrier) ⋙ F :=
    Functor.isoWhiskerRight (Functor.associator G GA K').symm _ ≪≫ σ
  have hσ₀ : NatTrans.IsMonoidal σ₀.hom := by dsimp [σ₀]; infer_instance
  have hσ' : ∀ w, CrossesAlong F (K'.obj (GA.obj (G.obj w))) (K.obj w) (σ₀.hom.app w) :=
    fun w => by
      have h : σ₀.hom.app w = σ.hom.app w := by
        simp [σ₀]
        exact Category.id_comp _
      rw [h]
      exact hσ w
  exact @nonempty_freeLeftComposite k _ Q Q₁ QA (BrTensCat.vect k) G _ GA _ (coevaluation ρX)
    (coevaluation ρA) hG hGA F (inferInstance : F.Monoidal) hF σ₀ hσ₀ hσ' r hrm hr
    j (inferInstance : (Prod.sectL X.bop.carrier (𝟙_ X.carrier) ⋙ ρX.functor).Monoidal)
    ι (inferInstance : (Prod.sectR (𝟙_ X.bop.carrier) X.carrier ⋙ ρX.functor).Monoidal)
    U hU
    (fun x => ⟨((PrTensorLemmas.prodSectIso ρX.functor).app x).symm ≪≫ β_ _ _⟩)
    i₁ (inferInstance : (Prod.sectL X.bop.carrier (𝟙_ A.carrier) ⋙ ρ₁.functor).Monoidal)
    i₂ (inferInstance : (Prod.sectR (𝟙_ X.bop.carrier) A.carrier ⋙ ρ₁.functor).Monoidal)
    (isCocontinuousLinear_iff.2 (Objects.isCocontinuousLinear_inSnd ρ₁))
    (isCocontDense_sections (C := X.bop.carrier) (D := A.carrier) (T := ρ₁.functor)
      (isCocontDense_brProduct (π := ρ₁)))
    (inFstSquare i ≪≫ Functor.leftUnitor _) (inSndSquare i)
    (coevaluationFstIso ρX) (coevaluationSndIso ρX)
    (Functor.isoWhiskerRight (inSndSquare iA ≪≫ Functor.leftUnitor _) _ ≪≫ coevaluationSndIso ρA)

end BraidedDualizability.BrTensModel.Duals
