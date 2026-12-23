/-
Restrictions carried along equivalences of left module categories.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Restriction
import Canon.Other.Proofs.Lemmas.Category.Linear.RestrictLeftLinear
import Canon.Lemmas.TensorCat.LineatorComp

/-!
# Restrictions along linear equivalences

* `BraidedDualizability.AdjointOne.Restriction.map`: a restriction of a left module category is
  one of every linearly equivalent left module category.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

/-- A linear functor carries an exchange of two acting objects to one. -/
theorem map_exchange {X : Type*} [Category X] [MonoidalCategory X] {M : Type*} [Category M]
    [MonoidalLeftAction X M] {M' : Type*} [Category M'] [MonoidalLeftAction X M'] (Ψ : M ⥤ M')
    [Ψ.LeftLinear X] {p q : X} {u : p ⊗ q ⟶ q ⊗ p} {y a b c : M} {f : q ⊙ₗ y ⟶ a}
    {f' : p ⊙ₗ a ⟶ c} {g : p ⊙ₗ y ⟶ b} {g' : q ⊙ₗ b ⟶ c}
    (he : p ⊴ₗ f ≫ f' = (αₗ p q y).inv ≫ u ⊵ₗ y ≫ (αₗ q p y).hom ≫ q ⊴ₗ g ≫ g') :
    p ⊴ₗ (μₗ Ψ q y ≫ Ψ.map f) ≫ μₗ Ψ p a ≫ Ψ.map f' =
      (αₗ p q (Ψ.obj y)).inv ≫ u ⊵ₗ Ψ.obj y ≫ (αₗ q p (Ψ.obj y)).hom ≫
        q ⊴ₗ (μₗ Ψ p y ≫ Ψ.map g) ≫ μₗ Ψ q b ≫ Ψ.map g' := by
  rw [MonoidalLeftAction.actionHomRight_comp, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, Category.assoc, μₗ_naturality_right_assoc, μₗ_naturality_right_assoc,
    ← Ψ.map_comp, he]
  simp only [Functor.map_comp]
  rw [← μₗ_associativity_assoc, μₗ_naturality_left_assoc]
  rw [← cancel_epi (αₗ p q (Ψ.obj y)).hom, Iso.hom_inv_id_assoc, ← μₗ_associativity_assoc,
    Iso.map_hom_inv_id_assoc]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C D : CentralAlgebra A B} {G : CentralAlgebra B A} {K : CentralAlgebra B B}
  {h : CentralAlgebra.MopPairing C G} {γ : CentralAlgebraComposition G D K}
  {J : CenteredBimodule D C}
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction K.carrier N]
  {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction K.carrier N']

/-- A restriction of a left module category is one of every linearly equivalent left module
category. -/
def Restriction.map (r : Restriction h γ J N) (Ψ : N ⥤ N') [Ψ.IsEquivalence]
    [Ψ.LeftLinear K.carrier] (hΨ : IsCocontinuousLinear k Ψ) : Restriction h γ J N' where
  functor := r.functor ⋙ Ψ
  cocontinuous := r.cocontinuous.comp hΨ
  fstLinear :=
    letI := restrictLeftAction h.functor J.carrier
    letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N
    letI := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N'
    letI := r.fstLinear
    letI := restrictLeftLinear (inclLeft G.carrier D.carrier ⋙ γ.proj) Ψ
    TensorCat.leftLinearComp r.functor Ψ
  sndLinear :=
    letI := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N
    letI := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N'
    letI := r.sndLinear
    letI := restrictLeftLinear (inclRight G.carrier D.carrier ⋙ γ.proj) Ψ
    TensorCat.leftLinearComp r.functor Ψ
  exchange g d x := by
    let _ := restrictLeftAction h.functor J.carrier
    let _ := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N
    let _ := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N
    let _ := r.fstLinear
    let _ := r.sndLinear
    let P : K.carrier := γ.proj.obj (g, 𝟙_ D.carrier)
    let Q : K.carrier := γ.proj.obj (𝟙_ G.carrier, d)
    let y := r.functor.obj x
    change MonoidalLeftAction.actionHomRight (C := K.carrier) P
          (μₗ Ψ Q y ≫ Ψ.map (μₗ r.functor d x)) ≫
        (μₗ Ψ P (r.functor.obj (d ⊙ₗ x)) ≫ Ψ.map (μₗ r.functor g (d ⊙ₗ x))) ≫
          Ψ.map (r.functor.map (BimoduleCategory.middle k d x (h.functor.obj g).unmop).hom) =
      (MonoidalLeftAction.actionAssocIso (C := K.carrier) P Q (Ψ.obj y)).inv ≫
        MonoidalLeftAction.actionHomLeft (C := K.carrier) (factorExchange γ g d).hom (Ψ.obj y) ≫
          (MonoidalLeftAction.actionAssocIso (C := K.carrier) Q P (Ψ.obj y)).hom ≫
            MonoidalLeftAction.actionHomRight (C := K.carrier) Q
                (μₗ Ψ P y ≫ Ψ.map (μₗ r.functor g x)) ≫
              μₗ Ψ Q (r.functor.obj (x ⊙ᵣ (h.functor.obj g).unmop)) ≫
                Ψ.map (μₗ r.functor d (x ⊙ᵣ (h.functor.obj g).unmop))
    have he := map_exchange (X := K.carrier) Ψ (p := P) (q := Q)
      (u := (factorExchange γ g d).hom) (f := μₗ r.functor d x)
      (f' := μₗ r.functor g (d ⊙ₗ x) ≫
        r.functor.map (BimoduleCategory.middle k d x (h.functor.obj g).unmop).hom)
      (g := μₗ r.functor g x) (g' := μₗ r.functor d (x ⊙ᵣ (h.functor.obj g).unmop))
      (r.exchange g d x)
    refine Eq.trans (congrArg (fun q ↦ _ ≫ q) ?_) he
    exact (Category.assoc _ _ _).trans (congrArg (fun q ↦ _ ≫ q) (Ψ.map_comp _ _).symm)
  middle a x := by
    let _ := restrictLeftAction h.functor J.carrier
    let _ := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N
    let _ := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N
    let _ := r.fstLinear
    let _ := r.sndLinear
    let u := γ.middle.hom.app a
    let y := r.functor.obj x
    change MonoidalLeftAction.actionHomLeft (C := K.carrier) u (Ψ.obj y) ≫
        μₗ Ψ (γ.proj.obj (𝟙_ G.carrier, D.leftFunctor.obj a)) y ≫
          Ψ.map (μₗ r.functor (D.leftFunctor.obj a) x) =
      (μₗ Ψ (γ.proj.obj (G.rightFunctor.obj a, 𝟙_ D.carrier)) y ≫
          Ψ.map (μₗ r.functor (G.rightFunctor.obj a) x)) ≫
        Ψ.map (r.functor.map (x ⊴ᵣ (h.rightIso.hom.app a).unmop ≫
          (J.centeredLeft.iso a x).inv))
    refine ((reassoc_of% (μₗ_naturality_left Ψ u y)) _).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (fun q ↦ _ ≫ q)
      (((Ψ.map_comp _ _).symm.trans (congrArg Ψ.map (r.middle a x))).trans (Ψ.map_comp _ _))

end BraidedDualizability.AdjointOne

end
