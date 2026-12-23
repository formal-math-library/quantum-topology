/-
Restrictions carried along equivalences of right module categories.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Restriction
import Canon.Other.Proofs.Lemmas.Category.Linear.RestrictLeftLinear
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction

/-!
# Restrictions along right linear equivalences

* `BraidedDualizability.AdjointOne.RightRestriction.map`: a restriction of a right module category
  is one of every linearly equivalent right module category.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

/-- A linear functor carries an exchange of two objects acting on the right to one. -/
theorem map_actExchange {W : Type*} [Category W] [MonoidalCategory W] {M : Type*} [Category M]
    [MonoidalRightAction W M] {M' : Type*} [Category M'] [MonoidalRightAction W M'] (Ψ : M ⥤ M')
    [Ψ.RightLinear W] {P Q : W} {σ : P ⊗ Q ≅ Q ⊗ P} {y a b c : M} {f : y ⊙ᵣ P ⟶ a}
    {f' : a ⊙ᵣ Q ⟶ c} {g : y ⊙ᵣ Q ⟶ b} {g' : b ⊙ᵣ P ⟶ c}
    (he : f ⊵ᵣ Q ≫ f' = (actExchange y σ).hom ≫ g ⊵ᵣ P ≫ g') :
    (μᵣ Ψ y P ≫ Ψ.map f) ⊵ᵣ Q ≫ μᵣ Ψ a Q ≫ Ψ.map f' =
      (actExchange (Ψ.obj y) σ).hom ≫
        (μᵣ Ψ y Q ≫ Ψ.map g) ⊵ᵣ P ≫ μᵣ Ψ b P ≫ Ψ.map g' := by
  rw [MonoidalRightAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, Category.assoc, μᵣ_naturality_left_assoc, μᵣ_naturality_left_assoc,
    ← Ψ.map_comp, he]
  simp only [actExchange, Functor.map_comp, Category.assoc]
  rw [← cancel_epi (αᵣ (Ψ.obj y) P Q).hom, Iso.hom_inv_id_assoc, ← μᵣ_associativity_assoc,
    Iso.map_hom_inv_id_assoc, ← μᵣ_naturality_right_assoc, μᵣ_associativity_assoc]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {G D : CentralAlgebra B A} {K : CentralAlgebra A A}
  {h : CentralAlgebra.MopPairing C G} {γ : CentralAlgebraComposition C D K}
  {J : CenteredBimodule G D}
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalRightAction K.carrier N]
  {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalRightAction K.carrier N']

/-- A restriction of a right module category is one of every linearly equivalent right module
category. -/
def RightRestriction.map (r : RightRestriction h γ J N) (Ψ : N ⥤ N') [Ψ.IsEquivalence]
    [Ψ.RightLinear K.carrier] (hΨ : IsCocontinuousLinear k Ψ) : RightRestriction h γ J N' where
  functor := r.functor ⋙ Ψ
  cocontinuous := r.cocontinuous.comp hΨ
  fstLinear :=
    letI := restrictRightAction γ.proj N
    letI := restrictRightAction γ.proj N'
    letI := pairLeftAction (D := D.carrier) h.functor N
    letI := pairLeftAction (D := D.carrier) h.functor N'
    letI := r.fstLinear
    letI := restrictRightLinear γ.proj Ψ
    letI := TensorCat.leftLinearMopOfRightLinear (D := C.carrier × D.carrier) Ψ
    letI := restrictLeftLinear (h.functor ⋙ mopMap (inclLeft C.carrier D.carrier)) Ψ
    TensorCat.leftLinearComp r.functor Ψ
  sndLinear :=
    letI := restrictRightAction γ.proj N
    letI := restrictRightAction γ.proj N'
    letI := pairRightAction (C := C.carrier) (D := D.carrier) N
    letI := pairRightAction (C := C.carrier) (D := D.carrier) N'
    letI := r.sndLinear
    letI := restrictRightLinear γ.proj Ψ
    letI := restrictRightLinear (inclRight C.carrier D.carrier) Ψ
    TensorCat.rightLinearComp r.functor Ψ
  exchange g x d := by
    let _ := restrictRightAction γ.proj N
    let _ := restrictRightAction γ.proj N'
    let _ := pairLeftAction (D := D.carrier) h.functor N
    let _ := pairRightAction (C := C.carrier) (D := D.carrier) N
    let _ := r.fstLinear
    let _ := r.sndLinear
    let _ := restrictRightLinear γ.proj Ψ
    let P : C.carrier × D.carrier := ((h.functor.obj g).unmop, 𝟙_ D.carrier)
    let Q : C.carrier × D.carrier := (𝟙_ C.carrier, d)
    let y := r.functor.obj x
    change (μᵣ Ψ y P ≫ Ψ.map (μₗ r.functor g x)) ⊵ᵣ Q ≫
        (μᵣ Ψ (r.functor.obj (g ⊙ₗ x)) Q ≫ Ψ.map (μᵣ r.functor (g ⊙ₗ x) d)) ≫
          Ψ.map (r.functor.map (BimoduleCategory.middle k g x d).hom) =
      (actExchange (Ψ.obj y) (pairSwap (h.functor.obj g).unmop d).symm).hom ≫
        (μᵣ Ψ y Q ≫ Ψ.map (μᵣ r.functor x d)) ⊵ᵣ P ≫
          μᵣ Ψ (r.functor.obj (x ⊙ᵣ d)) P ≫ Ψ.map (μₗ r.functor g (x ⊙ᵣ d))
    have he := map_actExchange (W := C.carrier × D.carrier) Ψ
      (f := μₗ r.functor g x)
      (f' := μᵣ r.functor (g ⊙ₗ x) d ≫
        r.functor.map (BimoduleCategory.middle k g x d).hom)
      (g := μᵣ r.functor x d) (g' := μₗ r.functor g (x ⊙ᵣ d)) (r.exchange g x d)
    refine Eq.trans (congrArg (fun q ↦ _ ≫ q) ?_) he
    exact (Category.assoc _ _ _).trans (congrArg (fun q ↦ _ ≫ q) (Ψ.map_comp _ _).symm)
  middle b x := by
    let _ := restrictRightAction γ.proj N
    let _ := pairLeftAction (D := D.carrier) h.functor N
    let _ := pairRightAction (C := C.carrier) (D := D.carrier) N
    let _ := r.fstLinear
    let _ := r.sndLinear
    let u := γ.proj.map ((inclLeft C.carrier D.carrier).map (h.leftIso.hom.app b).unmop) ≫
      γ.middle.hom.app b
    let y := r.functor.obj x
    change (μᵣ Ψ y (γ.proj.obj ((h.functor.obj (G.leftFunctor.obj b)).unmop, 𝟙_ D.carrier)) ≫
          Ψ.map (μₗ r.functor (G.leftFunctor.obj b) x)) ≫
        Ψ.map (r.functor.map (J.centeredLeft.iso b x).hom) =
      MonoidalRightAction.actionHomRight (C := K.carrier) (Ψ.obj y) u ≫
        μᵣ Ψ y (γ.proj.obj (𝟙_ C.carrier, D.leftFunctor.obj b)) ≫
          Ψ.map (μᵣ r.functor x (D.leftFunctor.obj b))
    refine Eq.trans ?_ ((reassoc_of% (μᵣ_naturality_right Ψ y u)) _).symm
    refine (Category.assoc _ _ _).trans (congrArg (fun q ↦ _ ≫ q) ?_)
    exact (Ψ.map_comp _ _).symm.trans ((congrArg Ψ.map (r.middle b x)).trans (Ψ.map_comp _ _))

end BraidedDualizability.AdjointOne

end
