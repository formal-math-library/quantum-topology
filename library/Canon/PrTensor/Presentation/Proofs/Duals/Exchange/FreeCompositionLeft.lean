import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.UnitLaw.Right
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.FreeComposition
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.FreeFactorLeft

/-!
# Compositions of an algebra on a free factor with a restricted identity

The mirror of `nonempty_freeRightComposition`: an algebra on a free factor, followed by the
identity restricted on the first side.

## Main results

* `BraidedDualizability.BrTensModel.Duals.nonempty_freeLeftComposition`,
  `nonempty_freeLeftComposite`
-/

open CategoryTheory MonoidalCategory
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel.Duals

universe u

variable {k : Type u} [Field k] {W B E : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {H : W.carrier ⥤ B.carrier} [H.Braided]

/-- A composition with the first factor changed to an algebra on a free factor. -/
theorem nonempty_freeLeftComposition_of {C : Canon.CentralAlgebra B B}
    {D : Canon.CentralAlgebra E W} {T : Canon.CentralAlgebra E B}
    (γ : Canon.CentralAlgebraComposition T C T) (hH : Canon.IsCocontinuousLinear k H)
    (F : D.carrier ⥤ T.carrier) [F.Monoidal] (hF : Canon.IsCocontinuousLinear k F)
    {σ : H ⋙ T.rightFunctor ≅ D.rightFunctor ⋙ F} [NatTrans.IsMonoidal σ.hom]
    (hσ : ∀ w, CrossesAlong F (T.central.right.obj (H.obj w)) (D.central.right.obj w)
      (σ.hom.app w))
    {ρ : T.leftFunctor ≅ D.leftFunctor ⋙ F} [NatTrans.IsMonoidal ρ.hom]
    (hρ : ∀ e, CrossesAlong F (T.central.left.obj e) (D.central.left.obj e) (ρ.hom.app e))
    (j : D.carrier ⥤ W.carrier) [j.Monoidal] (ι : D.carrier ⥤ W.carrier) [ι.Monoidal]
    {U : D.carrier × D.carrier ⥤ W.carrier} (hU : TensDual.IsCocontDense k U)
    (hUι : ∀ x, Nonempty (U.obj x ≅ ι.obj x.2 ⊗ j.obj x.1))
    (i₁ : D.carrier ⥤ C.carrier) [i₁.Monoidal] (i₂ : T.carrier ⥤ C.carrier) [i₂.Monoidal]
    (hi₂ : Canon.IsCocontinuousLinear k i₂)
    (hV : TensDual.IsCocontDense k (i₁.prod i₂ ⋙ tensor C.carrier))
    (a : j ⋙ (Objects.restrictSource C H hH).leftFunctor ≅ i₁)
    (b : ι ⋙ (Objects.restrictSource C H hH).leftFunctor ≅ F ⋙ i₂)
    (la : j ⋙ D.rightFunctor ≅ 𝟭 D.carrier) (lb : ι ⋙ D.rightFunctor ≅ 𝟭 D.carrier)
    (u : i₂ ⋙ Canon.inclRight T.carrier C.carrier ⋙ γ.proj ≅ 𝟭 T.carrier) :
    Nonempty (Canon.CentralAlgebraComposition D (Objects.restrictSource C H hH) T) := by
  let u' : i₂ ⋙ Canon.inclRight D.carrier C.carrier ⋙ changeLeftProj γ F ≅ 𝟭 T.carrier :=
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (inclRightChangeLeft _ F) γ.proj) ≪≫ u
  have hR : PrTensor.IsCocontinuousLinear k (Objects.restrictSource C H hH).leftFunctor :=
    ⟨(Objects.restrictSource C H hH).central.left_additive,
      (Objects.restrictSource C H hH).central.left_linear,
      (Objects.restrictSource C H hH).central.left_preservesColimits⟩
  have hL : PrTensor.IsCocontinuousLinear k D.rightFunctor :=
    ⟨D.central.right_additive, D.central.right_linear, D.central.right_preservesColimits⟩
  exact ⟨changeLeftComposition γ hH F hσ hρ hF
    (isBalancedDeligneKellyProduct_freeLeft (isPrTensor_carrier C.toTensorCat)
      (isPrTensor_carrier D.toTensorCat) (isPrTensor_carrier T.toTensorCat) j ι hU hUι i₁ i₂
      (isCocontinuousLinear_iff.2 hi₂) hV F _ hR _ hL a b la lb
      (changeLeftProj γ F) (isCocontinuousBilinear_changeLeftProj γ F hF)
      (changeLeftMiddle γ F σ) u')⟩

/-- An algebra on a free factor, followed by the identity restricted on the first side. -/
theorem nonempty_freeLeftComposition {D : Canon.CentralAlgebra E W} {T : Canon.CentralAlgebra E B}
    (hH : Canon.IsCocontinuousLinear k H) (F : D.carrier ⥤ T.carrier) [F.Monoidal]
    (hF : Canon.IsCocontinuousLinear k F)
    {σ : H ⋙ T.rightFunctor ≅ D.rightFunctor ⋙ F} [NatTrans.IsMonoidal σ.hom]
    (hσ : ∀ w, CrossesAlong F (T.central.right.obj (H.obj w)) (D.central.right.obj w)
      (σ.hom.app w))
    {ρ : T.leftFunctor ≅ D.leftFunctor ⋙ F} [NatTrans.IsMonoidal ρ.hom]
    (hρ : ∀ e, CrossesAlong F (T.central.left.obj e) (D.central.left.obj e) (ρ.hom.app e))
    (j : D.carrier ⥤ W.carrier) [j.Monoidal] (ι : D.carrier ⥤ W.carrier) [ι.Monoidal]
    {U : D.carrier × D.carrier ⥤ W.carrier} (hU : TensDual.IsCocontDense k U)
    (hUι : ∀ x, Nonempty (U.obj x ≅ ι.obj x.2 ⊗ j.obj x.1))
    (i₁ : D.carrier ⥤ B.carrier) [i₁.Monoidal] (i₂ : T.carrier ⥤ B.carrier) [i₂.Monoidal]
    (hi₂ : Canon.IsCocontinuousLinear k i₂)
    (hV : TensDual.IsCocontDense k (i₁.prod i₂ ⋙ tensor B.carrier))
    (a : j ⋙ H ≅ i₁) (b : ι ⋙ H ≅ F ⋙ i₂) (la : j ⋙ D.rightFunctor ≅ 𝟭 D.carrier)
    (lb : ι ⋙ D.rightFunctor ≅ 𝟭 D.carrier) (v : i₂ ⋙ T.rightFunctor ≅ 𝟭 T.carrier) :
    Nonempty (Canon.CentralAlgebraComposition D
      (Objects.restrictSource (Canon.CentralAlgebra.id B) H hH) T) := by
  let i₁' : D.carrier ⥤ (Canon.CentralAlgebra.id B).carrier := i₁
  let i₂' : T.carrier ⥤ (Canon.CentralAlgebra.id B).carrier := i₂
  let _ : i₁'.Monoidal := ‹i₁.Monoidal›
  let _ : i₂'.Monoidal := ‹i₂.Monoidal›
  exact nonempty_freeLeftComposition_of (Canon.CentralAlgebraComposition.rightUnit (C := T)) hH F
    hF hσ hρ j ι hU hUι i₁' i₂' hi₂ hV
    (NatIso.ofComponents (fun x => a.app x) fun f => a.hom.naturality f)
    (NatIso.ofComponents (fun x => b.app x) fun f => b.hom.naturality f) la lb
    (NatIso.ofComponents
      (fun x => (Canon.CentralAlgebraComposition.rightUnit (C := T)).rightIso.symm.app
        (i₂.obj x) ≪≫ v.app x)
      fun f => by
        have h := (Canon.CentralAlgebraComposition.rightUnit (C := T)).rightIso.inv.naturality
          (i₂.map f)
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (v.hom.naturality f)).trans
            (Category.assoc _ _ _).symm))))

section Translated

open PrTensor

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {X₀ P₁ PA V : BrTensCat k} {H : X₀.carrier ⥤ P₁.carrier} [H.Braided]
  {HA : P₁.carrier ⥤ PA.carrier} [HA.Braided] (CX : CentralAlg V X₀) (CA : CentralAlg V PA)

attribute [local instance] algMonoidalPreadditive algMonoidalLinear algLeftFunctorMonoidal
  algRightFunctorMonoidal

/-- A cell on a free factor, followed by the identity restricted on the first side, in cells. -/
theorem nonempty_freeLeftComposite (hH : Canon.IsCocontinuousLinear k H)
    (hHA : Canon.IsCocontinuousLinear k HA) (F : CX.carrier ⥤ CA.carrier) [F.Monoidal]
    (hF : IsCocontinuousLinear k F)
    (σ : (H ⋙ HA ⋙ CA.right) ⋙ Center.forget CA.carrier ≅
      (CX.right ⋙ Center.forget CX.carrier) ⋙ F) [NatTrans.IsMonoidal σ.hom]
    (hσ : ∀ w, CrossesAlong F (CA.right.obj (HA.obj (H.obj w))) (CX.right.obj w) (σ.hom.app w))
    (ρ : CA.left ⋙ Center.forget CA.carrier ≅ (CX.left ⋙ Center.forget CX.carrier) ⋙ F)
    [NatTrans.IsMonoidal ρ.hom]
    (hρ : ∀ v, CrossesAlong F (CA.left.obj v) (CX.left.obj v) (ρ.hom.app v))
    (j : CX.carrier ⥤ X₀.carrier) [j.Monoidal] (ι : CX.carrier ⥤ X₀.carrier) [ι.Monoidal]
    {U : CX.carrier × CX.carrier ⥤ X₀.carrier} (hU : TensDual.IsCocontDense k U)
    (hUι : ∀ x, Nonempty (U.obj x ≅ ι.obj x.2 ⊗ j.obj x.1))
    (i₁ : CX.carrier ⥤ P₁.carrier) [i₁.Monoidal] (i₂ : CA.carrier ⥤ P₁.carrier) [i₂.Monoidal]
    (hi₂ : IsCocontinuousLinear k i₂)
    (hV : TensDual.IsCocontDense k (i₁.prod i₂ ⋙ tensor P₁.carrier))
    (a : j ⋙ H ≅ i₁) (b : ι ⋙ H ≅ F ⋙ i₂)
    (la : j ⋙ CX.right ⋙ Center.forget CX.carrier ≅ 𝟭 CX.carrier)
    (lb : ι ⋙ CX.right ⋙ Center.forget CX.carrier ≅ 𝟭 CX.carrier)
    (v : (i₂ ⋙ HA) ⋙ CA.right ⋙ Center.forget CA.carrier ≅ 𝟭 CA.carrier) :
    Nonempty (CentralAlg.Composite CX
      (algBack (Objects.restrictSource (Canon.CentralAlgebra.id (br P₁)) (brFunctor H) hH))
      (algBack (Objects.restrictTarget (alg CA) (brFunctor HA) hHA))) := by
  let T := Objects.restrictTarget (alg CA) (brFunctor HA) hHA
  let _ : T.rightFunctor.Monoidal :=
    (inferInstance : ((HA ⋙ CA.right) ⋙ Center.forget CA.carrier).Monoidal)
  let _ : T.leftFunctor.Monoidal :=
    (inferInstance : (CA.left ⋙ Center.forget CA.carrier).Monoidal)
  let σ₀ : H ⋙ (HA ⋙ CA.right) ⋙ Center.forget CA.carrier ≅
      (CX.right ⋙ Center.forget CX.carrier) ⋙ F :=
    (Functor.associator _ _ _).symm ≪≫ σ
  have hσ₀ : NatTrans.IsMonoidal σ₀.hom := by dsimp [σ₀]; infer_instance
  let σ' : brFunctor H ⋙ T.rightFunctor ≅ (alg CX).rightFunctor ⋙ F := σ₀
  have : NatTrans.IsMonoidal σ'.hom := hσ₀
  let ρ' : T.leftFunctor ≅ (alg CX).leftFunctor ⋙ F := ρ
  have : NatTrans.IsMonoidal ρ'.hom := ‹NatTrans.IsMonoidal ρ.hom›
  have hσ' : ∀ w, CrossesAlong F (CA.right.obj (HA.obj (H.obj w))) (CX.right.obj w)
      (σ₀.hom.app w) := fun w => by
    have e : σ₀.hom.app w = σ.hom.app w := by
      simp [σ₀]
    rw [e]
    exact hσ w
  obtain ⟨γ⟩ := @nonempty_freeLeftComposition k _ (br X₀) (br P₁) (br V) (brFunctor H) _ (alg CX) T
    hH F _ (isCocontinuousLinear_iff.1 hF) σ' ‹_› hσ' ρ' ‹_› hρ j ‹j.Monoidal›
    ι ‹ι.Monoidal› U hU hUι i₁ ‹i₁.Monoidal› i₂ ‹i₂.Monoidal›
    (isCocontinuousLinear_iff.1 hi₂) hV a b la lb
    (NatIso.ofComponents (fun c => v.app c) fun f => v.hom.naturality f)
  exact ⟨compositeBack (CentralStructureIso.compositionTarget (algBackIso T).symm
    (CentralStructureIso.compositionSnd
      (algBackIso (Objects.restrictSource (Canon.CentralAlgebra.id (br P₁))
        (brFunctor H) hH)).symm γ))⟩

end Translated

end BraidedDualizability.BrTensModel.Duals
