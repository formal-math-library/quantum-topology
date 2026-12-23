import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Composites
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Left
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Right
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.FactorChange
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.FreeFactor
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.ProductMap

/-!
# Compositions of a restricted identity with an algebra on a free factor

Let `T` be an algebra from `B` and `D` one from `W`, generated over the images of two copies of
`D`, and let `F : D ⥤ T` carry the central functors of `D` to those of `T`. If `B` is generated
by a copy of `D` and one of `T`, then `T` is the composite of the identity of `B`, restricted
along `W ⥤ B`, with `D`.

## Main results

* `BraidedDualizability.BrTensModel.Duals.nonempty_freeRightComposition`
-/

open CategoryTheory MonoidalCategory
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

universe u

variable {k : Type u} [Field k] {W B E : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {H : W.carrier ⥤ B.carrier} [H.Braided]

/-- A composition with the second factor changed to an algebra on a free factor. -/
theorem nonempty_freeRightComposition_of {C : Canon.CentralAlgebra B B}
    {D : Canon.CentralAlgebra W E} {T : Canon.CentralAlgebra B E}
    (γ : Canon.CentralAlgebraComposition C T T) (hH : Canon.IsCocontinuousLinear k H)
    (F : D.carrier ⥤ T.carrier) [F.Monoidal] (hF : Canon.IsCocontinuousLinear k F)
    {σ : H ⋙ T.leftFunctor ≅ D.leftFunctor ⋙ F} [NatTrans.IsMonoidal σ.hom]
    (hσ : ∀ w, CrossesAlong F (T.central.left.obj (H.obj w)) (D.central.left.obj w) (σ.hom.app w))
    {ρ : T.rightFunctor ≅ D.rightFunctor ⋙ F} [NatTrans.IsMonoidal ρ.hom]
    (hρ : ∀ e, CrossesAlong F (T.central.right.obj e) (D.central.right.obj e) (ρ.hom.app e))
    (j : D.carrier ⥤ W.carrier) [j.Monoidal] (ι : D.carrier ⥤ W.carrier) [ι.Monoidal]
    {U : D.carrier × D.carrier ⥤ W.carrier} (hU : TensDual.IsCocontDense k U)
    (hUι : ∀ x, Nonempty (U.obj x ≅ ι.obj x.2 ⊗ j.obj x.1))
    (i₁ : D.carrier ⥤ C.carrier) [i₁.Monoidal] (i₂ : T.carrier ⥤ C.carrier) [i₂.Monoidal]
    (hi₂ : Canon.IsCocontinuousLinear k i₂)
    (hV : TensDual.IsCocontDense k (i₂.prod i₁ ⋙ tensor C.carrier))
    (a : j ⋙ (Objects.restrictTarget C H hH).rightFunctor ≅ i₁)
    (b : ι ⋙ (Objects.restrictTarget C H hH).rightFunctor ≅ F ⋙ i₂)
    (la : j ⋙ D.leftFunctor ≅ 𝟭 D.carrier) (lb : ι ⋙ D.leftFunctor ≅ 𝟭 D.carrier)
    (u : i₂ ⋙ Canon.inclLeft C.carrier T.carrier ⋙ γ.proj ≅ 𝟭 T.carrier) :
    Nonempty (Canon.CentralAlgebraComposition (Objects.restrictTarget C H hH) D T) := by
  let u' : i₂ ⋙ Canon.inclLeft C.carrier D.carrier ⋙ changeRightProj γ F ≅ 𝟭 T.carrier :=
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (inclLeftChangeRight _ F) γ.proj) ≪≫ u
  have hR : PrTensor.IsCocontinuousLinear k (Objects.restrictTarget C H hH).rightFunctor :=
    ⟨(Objects.restrictTarget C H hH).central.right_additive,
      (Objects.restrictTarget C H hH).central.right_linear,
      (Objects.restrictTarget C H hH).central.right_preservesColimits⟩
  have hL : PrTensor.IsCocontinuousLinear k D.leftFunctor :=
    ⟨D.central.left_additive, D.central.left_linear, D.central.left_preservesColimits⟩
  exact ⟨changeRightComposition γ hH F hσ hρ hF
    (isBalancedDeligneKellyProduct_freeRight (isPrTensor_carrier C.toTensorCat)
      (isPrTensor_carrier D.toTensorCat) (isPrTensor_carrier T.toTensorCat) j ι hU hUι i₁ i₂
      (isCocontinuousLinear_iff.2 hi₂) hV F _ hR _ hL a b la lb
      (changeRightProj γ F) (isCocontinuousBilinear_changeRightProj γ F hF)
      (changeRightMiddle γ F σ) u')⟩

/-- The identity restricted on the second side, followed by an algebra on a free factor. -/
theorem nonempty_freeRightComposition {D : Canon.CentralAlgebra W E} {T : Canon.CentralAlgebra B E}
    (hH : Canon.IsCocontinuousLinear k H) (F : D.carrier ⥤ T.carrier) [F.Monoidal]
    (hF : Canon.IsCocontinuousLinear k F)
    {σ : H ⋙ T.leftFunctor ≅ D.leftFunctor ⋙ F} [NatTrans.IsMonoidal σ.hom]
    (hσ : ∀ w, CrossesAlong F (T.central.left.obj (H.obj w)) (D.central.left.obj w) (σ.hom.app w))
    {ρ : T.rightFunctor ≅ D.rightFunctor ⋙ F} [NatTrans.IsMonoidal ρ.hom]
    (hρ : ∀ e, CrossesAlong F (T.central.right.obj e) (D.central.right.obj e) (ρ.hom.app e))
    (j : D.carrier ⥤ W.carrier) [j.Monoidal] (ι : D.carrier ⥤ W.carrier) [ι.Monoidal]
    {U : D.carrier × D.carrier ⥤ W.carrier} (hU : TensDual.IsCocontDense k U)
    (hUι : ∀ x, Nonempty (U.obj x ≅ ι.obj x.2 ⊗ j.obj x.1))
    (i₁ : D.carrier ⥤ B.carrier) [i₁.Monoidal] (i₂ : T.carrier ⥤ B.carrier) [i₂.Monoidal]
    (hi₂ : Canon.IsCocontinuousLinear k i₂)
    (hV : TensDual.IsCocontDense k (i₂.prod i₁ ⋙ tensor B.carrier))
    (a : j ⋙ H ≅ i₁) (b : ι ⋙ H ≅ F ⋙ i₂) (la : j ⋙ D.leftFunctor ≅ 𝟭 D.carrier)
    (lb : ι ⋙ D.leftFunctor ≅ 𝟭 D.carrier) (v : i₂ ⋙ T.leftFunctor ≅ 𝟭 T.carrier) :
    Nonempty (Canon.CentralAlgebraComposition
      (Objects.restrictTarget (Canon.CentralAlgebra.id B) H hH) D T) := by
  let i₁' : D.carrier ⥤ (Canon.CentralAlgebra.id B).carrier := i₁
  let i₂' : T.carrier ⥤ (Canon.CentralAlgebra.id B).carrier := i₂
  let _ : i₁'.Monoidal := ‹i₁.Monoidal›
  let _ : i₂'.Monoidal := ‹i₂.Monoidal›
  exact nonempty_freeRightComposition_of (Canon.CentralAlgebraComposition.leftUnit (C := T)) hH F
    hF hσ hρ j ι hU hUι i₁' i₂' hi₂ hV
    (NatIso.ofComponents (fun x => a.app x) fun f => a.hom.naturality f)
    (NatIso.ofComponents (fun x => b.app x) fun f => b.hom.naturality f) la lb
    (NatIso.ofComponents
      (fun x => (Canon.CentralAlgebraComposition.leftUnit (C := T)).leftIso.symm.app (i₂.obj x) ≪≫
        v.app x)
      fun {x y} f => by
        have h := (Canon.CentralAlgebraComposition.leftUnit (C := T)).leftIso.inv.naturality
          (i₂.map f)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (v.hom.naturality f)).trans
            (Category.assoc _ _ _).symm))))

section Translated

open PrTensor

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {X₀ P₁ PA V : BrTensCat k} {H : X₀.carrier ⥤ P₁.carrier} [H.Braided]
  {HA : P₁.carrier ⥤ PA.carrier} [HA.Braided] (CX : CentralAlg X₀ V) (CA : CentralAlg PA V)

/-- The tensor product of a translated tensor category is additive. -/
theorem algMonoidalPreadditive {Y Z : BrTensCat k} (C : CentralAlg Y Z) :
    MonoidalPreadditive (alg C).carrier :=
  (alg C).monoidalPreadditive

attribute [local instance] algMonoidalPreadditive

/-- The tensor product of a translated tensor category is linear. -/
theorem algMonoidalLinear {Y Z : BrTensCat k} (C : CentralAlg Y Z) :
    MonoidalLinear k (alg C).carrier :=
  (alg C).monoidalLinear

/-- The restriction of a central functor to the first category is monoidal. -/
@[instance_reducible]
noncomputable def algLeftFunctorMonoidal {Y Z : BrTensCat k} (C : CentralAlg Y Z) :
    (alg C).leftFunctor.Monoidal :=
  inferInstanceAs (C.left ⋙ Center.forget C.carrier).Monoidal

/-- The restriction of a central functor to the second category is monoidal. -/
@[instance_reducible]
noncomputable def algRightFunctorMonoidal {Y Z : BrTensCat k} (C : CentralAlg Y Z) :
    (alg C).rightFunctor.Monoidal :=
  inferInstanceAs (C.right ⋙ Center.forget C.carrier).Monoidal

attribute [local instance] algMonoidalLinear algLeftFunctorMonoidal algRightFunctorMonoidal

/-- The identity restricted on the second side, followed by a cell on a free factor, in cells. -/
theorem nonempty_freeRightComposite (hH : Canon.IsCocontinuousLinear k H)
    (hHA : Canon.IsCocontinuousLinear k HA) (F : CX.carrier ⥤ CA.carrier) [F.Monoidal]
    (hF : IsCocontinuousLinear k F)
    (σ : (H ⋙ HA ⋙ CA.left) ⋙ Center.forget CA.carrier ≅
      (CX.left ⋙ Center.forget CX.carrier) ⋙ F) [NatTrans.IsMonoidal σ.hom]
    (hσ : ∀ w, CrossesAlong F (CA.left.obj (HA.obj (H.obj w))) (CX.left.obj w) (σ.hom.app w))
    (ρ : CA.right ⋙ Center.forget CA.carrier ≅ (CX.right ⋙ Center.forget CX.carrier) ⋙ F)
    [NatTrans.IsMonoidal ρ.hom]
    (hρ : ∀ v, CrossesAlong F (CA.right.obj v) (CX.right.obj v) (ρ.hom.app v))
    (j : CX.carrier ⥤ X₀.carrier) [j.Monoidal] (ι : CX.carrier ⥤ X₀.carrier) [ι.Monoidal]
    {U : CX.carrier × CX.carrier ⥤ X₀.carrier} (hU : TensDual.IsCocontDense k U)
    (hUι : ∀ x, Nonempty (U.obj x ≅ ι.obj x.2 ⊗ j.obj x.1))
    (i₁ : CX.carrier ⥤ P₁.carrier) [i₁.Monoidal] (i₂ : CA.carrier ⥤ P₁.carrier) [i₂.Monoidal]
    (hi₂ : IsCocontinuousLinear k i₂)
    (hV : TensDual.IsCocontDense k (i₂.prod i₁ ⋙ tensor P₁.carrier))
    (a : j ⋙ H ≅ i₁) (b : ι ⋙ H ≅ F ⋙ i₂)
    (la : j ⋙ CX.left ⋙ Center.forget CX.carrier ≅ 𝟭 CX.carrier)
    (lb : ι ⋙ CX.left ⋙ Center.forget CX.carrier ≅ 𝟭 CX.carrier)
    (v : (i₂ ⋙ HA) ⋙ CA.left ⋙ Center.forget CA.carrier ≅ 𝟭 CA.carrier) :
    Nonempty (CentralAlg.Composite
      (algBack (Objects.restrictTarget (Canon.CentralAlgebra.id (br P₁)) (brFunctor H) hH)) CX
      (algBack (Objects.restrictSource (alg CA) (brFunctor HA) hHA))) := by
  let T := Objects.restrictSource (alg CA) (brFunctor HA) hHA
  let _ : T.leftFunctor.Monoidal :=
    (inferInstance : ((HA ⋙ CA.left) ⋙ Center.forget CA.carrier).Monoidal)
  let _ : T.rightFunctor.Monoidal :=
    (inferInstance : (CA.right ⋙ Center.forget CA.carrier).Monoidal)
  let σ₀ : H ⋙ (HA ⋙ CA.left) ⋙ Center.forget CA.carrier ≅
      (CX.left ⋙ Center.forget CX.carrier) ⋙ F :=
    (Functor.associator _ _ _).symm ≪≫ σ
  have hσ₀ : NatTrans.IsMonoidal σ₀.hom := by dsimp [σ₀]; infer_instance
  let σ' : brFunctor H ⋙ T.leftFunctor ≅ (alg CX).leftFunctor ⋙ F := σ₀
  have : NatTrans.IsMonoidal σ'.hom := hσ₀
  let ρ' : T.rightFunctor ≅ (alg CX).rightFunctor ⋙ F := ρ
  have : NatTrans.IsMonoidal ρ'.hom := ‹NatTrans.IsMonoidal ρ.hom›
  have hσ' : ∀ w, CrossesAlong F (CA.left.obj (HA.obj (H.obj w))) (CX.left.obj w)
      (σ₀.hom.app w) := fun w => by
    have e : σ₀.hom.app w = σ.hom.app w := by
      simp [σ₀]
    rw [e]
    exact hσ w
  obtain ⟨γ⟩ := @nonempty_freeRightComposition k _ (br X₀) (br P₁) (br V) (brFunctor H) _ (alg CX) T
    hH F _ (isCocontinuousLinear_iff.1 hF) σ' ‹_› hσ' ρ' ‹_› hρ j ‹j.Monoidal›
    ι ‹ι.Monoidal› U hU hUι i₁ ‹i₁.Monoidal›
    i₂ ‹i₂.Monoidal›
    (isCocontinuousLinear_iff.1 hi₂) hV a b la lb
    (NatIso.ofComponents (fun c => v.app c) fun f => v.hom.naturality f)
  exact ⟨compositeBack (CentralStructureIso.compositionTarget (algBackIso T).symm
    (CentralStructureIso.compositionFst
      (algBackIso (Objects.restrictTarget (Canon.CentralAlgebra.id (br P₁))
        (brFunctor H) hH)).symm γ))⟩

end Translated

end BraidedDualizability.BrTensModel.Duals
