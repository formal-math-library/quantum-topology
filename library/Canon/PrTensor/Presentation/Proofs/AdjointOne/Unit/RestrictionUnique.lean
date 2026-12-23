/-
Bimodules with a common right module category over a composite are equivalent.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.Restriction
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.RestrictionUnique
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction

/-!
# Uniqueness of restrictions of right module categories

* `BraidedDualizability.AdjointOne.areEquivalent_of_rightRestriction`: two centred bimodules that
  restrict the same right module category are equivalent, when transformations out of cocontinuous
  functors on the outer base are determined at the unit.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {G D : CentralAlgebra B A} {K : CentralAlgebra A A}
  {h : CentralAlgebra.MopPairing C G} {γ : CentralAlgebraComposition C D K}
  {J J' : CenteredBimodule G D}
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalRightAction K.carrier N]

/-- Centred bimodules restricting the same right module category are equivalent. -/
theorem areEquivalent_of_rightRestriction
    (hA : ∀ {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] {P P' : A.carrier ⥤ L},
      IsCocontinuousLinear k P → ∀ {α β : P ⟶ P'}, α.app (𝟙_ _) = β.app (𝟙_ _) → α = β)
    (r : RightRestriction h γ J N) (r' : RightRestriction h γ J' N) : J.AreEquivalent J' := by
  let Φ := r.functor
  let Φ' := r'.functor
  let F := Φ ⋙ Φ'.asEquivalence.inverse
  have hF : IsCocontinuousLinear k F := by
    obtain ⟨_, _, _⟩ := r.cocontinuous
    have : Φ'.asEquivalence.functor.Additive := r'.cocontinuous.additive
    have : Φ'.asEquivalence.functor.Linear k := r'.cocontinuous.linear
    have : Φ'.asEquivalence.inverse.Additive := Φ'.asEquivalence.inverse_additive
    exact ⟨inferInstanceAs (Φ ⋙ Φ'.asEquivalence.inverse).Additive,
      inferInstanceAs ((Φ ⋙ Φ'.asEquivalence.inverse).Linear k),
      inferInstanceAs (Limits.PreservesColimitsOfSize.{v, v} (Φ ⋙ Φ'.asEquivalence.inverse))⟩
  let _ := restrictRightAction γ.proj N
  let _ := pairLeftAction (D := D.carrier) h.functor N
  let _ := pairRightAction (C := C.carrier) (D := D.carrier) N
  let _ := r.sndLinear
  let _ := r'.sndLinear
  obtain ⟨μg, hg⟩ := exists_leftLinear_reflected (C := G.carrier) Φ Φ' r.fstLinear r'.fstLinear
  obtain ⟨μd, hd⟩ := exists_leftLinear_reflected (C := D.carrierᴹᵒᵖ) Φ Φ'
    (TensorCat.leftLinearMopOfRightLinear Φ) (TensorCat.leftLinearMopOfRightLinear Φ')
  let _ := r.fstLinear
  let _ := r'.fstLinear
  let _ : F.LeftLinear G.carrier := μg
  let μr : F.RightLinear D.carrier := by
    let _ : F.LeftLinear D.carrierᴹᵒᵖ := μd
    exact TensorCat.rightLinearOfLeftLinearMop F
  let _ : F.RightLinear D.carrier := μr
  let mid (M : CenteredBimodule G D) (g : G.carrier) (x : M.carrier) (d : D.carrier) :=
    (BimoduleCategory.middle k g x d).hom
  let W := C.carrier × D.carrier
  let T : BimoduleFunctor k G.carrier D.carrier J.carrier J'.carrier :=
    { toFunctor := F
      rightExactLinear := hF.isRightExactLinear
      leftLinear := μg
      rightLinear := μr
      μ_middle := fun g z d ↦ by
        change μₗ F g z ⊵ᵣ d ≫ μᵣ F (g ⊙ₗ z) d ≫ F.map (mid J g z d) =
          mid J' g (F.obj z) d ≫ g ⊴ₗ μᵣ F z d ≫ μₗ F g (z ⊙ᵣ d)
        let P : W := ((h.functor.obj g).unmop, 𝟙_ D.carrier)
        let Q : W := (𝟙_ C.carrier, d)
        have Hg : IsReflected (X := Wᴹᵒᵖ) (p := mop P)
            (compInverseIso Φ Φ') (a := fun x : J.carrier ↦ g ⊙ₗ x)
            (a' := (MonoidalLeftAction.actionLeft J'.carrier g).obj)
            (fun x ↦ μₗ Φ g x) (fun x ↦ μₗ Φ' g x) (fun x ↦ μₗ F g x) := hg g
        have Hd : IsReflected (X := Wᴹᵒᵖ) (p := mop Q)
            (compInverseIso Φ Φ') (a := fun x : J.carrier ↦ x ⊙ᵣ d)
            (a' := (MonoidalRightAction.actionRight J'.carrier d).obj)
            (fun x ↦ μᵣ Φ x d) (fun x ↦ μᵣ Φ' x d) (fun x ↦ μᵣ F x d) := hd (mop d)
        refine (Category.assoc _ _ _).symm.trans ?_
        refine IsReflected.comp_map
          (IsReflected.tensor (A' := MonoidalRightAction.actionRight J'.carrier d) Hd Hg
            (fun f ↦ μᵣ_naturality_left Φ' f d))
          (IsReflected.tensor (A' := MonoidalLeftAction.actionLeft J'.carrier g) Hg Hd
            (fun f ↦ μₗ_naturality_right Φ' g f))
          (fun x ↦ IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso'
            ((MonoidalRightAction.actionRight N Q).mapIso
              (Functor.LeftLinear.μₗIso Φ' g x)).isIso_hom
            (Functor.RightLinear.μᵣIso Φ' (g ⊙ₗ x : J'.carrier) d).isIso_hom))
          (u := (pairSwap (h.functor.obj g).unmop d).symm.hom.mop)
          (w := fun x ↦ mid J g x d) (w' := fun x ↦ mid J' g x d) (fun x ↦ ?_) (fun x ↦ ?_) z
        · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
          refine Eq.trans ?_ (congrArg (_ ≫ ·) (r.exchange g x d)).symm
          simp only [pairMiddle, actExchange, Category.assoc]
          exact (Iso.hom_inv_id_assoc _ _).symm
        · refine Eq.trans ?_ ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
          refine Eq.trans ?_ (congrArg (_ ≫ ·) (r'.exchange g x d)).symm
          simp only [pairMiddle, actExchange, Category.assoc]
          exact (Iso.hom_inv_id_assoc _ _).symm }
  refine ⟨{ functor := T, preservesColimits := hF.preservesColimits,
            centered_left := fun b z ↦ ?_, centered_right := fun a z ↦ ?_ }, ?_⟩
  · change μₗ F (G.leftFunctor.obj b) z ≫ F.map (J.centeredLeft.iso b z).hom =
      (J'.centeredLeft.iso b (F.obj z)).hom ≫ μᵣ F z (D.leftFunctor.obj b)
    let p : K.carrier := γ.proj.obj ((h.functor.obj (G.leftFunctor.obj b)).unmop, 𝟙_ D.carrier)
    let q : K.carrier := γ.proj.obj (𝟙_ C.carrier, D.leftFunctor.obj b)
    let u : p ⟶ q := γ.proj.map ((inclLeft C.carrier D.carrier).map (h.leftIso.hom.app b).unmop) ≫
      γ.middle.hom.app b
    have Hg : IsReflected (X := K.carrierᴹᵒᵖ) (p := mop p)
        (compInverseIso Φ Φ') (a := fun x : J.carrier ↦ G.leftFunctor.obj b ⊙ₗ x)
        (a' := fun x : J'.carrier ↦ G.leftFunctor.obj b ⊙ₗ x)
        (fun x ↦ μₗ Φ (G.leftFunctor.obj b) x) (fun x ↦ μₗ Φ' (G.leftFunctor.obj b) x)
        (fun x ↦ μₗ F (G.leftFunctor.obj b) x) := hg _
    have Hd : IsReflected (X := K.carrierᴹᵒᵖ) (p := mop q)
        (compInverseIso Φ Φ') (a := fun x : J.carrier ↦ x ⊙ᵣ D.leftFunctor.obj b)
        (a' := fun x : J'.carrier ↦ x ⊙ᵣ D.leftFunctor.obj b)
        (fun x ↦ μᵣ Φ x (D.leftFunctor.obj b)) (fun x ↦ μᵣ Φ' x (D.leftFunctor.obj b))
        (fun x ↦ μᵣ F x (D.leftFunctor.obj b)) := hd (mop _)
    exact IsReflected.comp_map (u := u.mop) Hg Hd
      (fun x ↦ (Functor.LeftLinear.μₗIso Φ' (G.leftFunctor.obj b) x).isIso_hom)
      (w := fun x ↦ (J.centeredLeft.iso b x).hom) (w' := fun x ↦ (J'.centeredLeft.iso b x).hom)
      (fun x ↦ (r.middle b x).symm) (fun x ↦ (r'.middle b x).symm) z
  · let P : A.carrier ⥤ J'.carrier := (G.central.right ⋙ DrinfeldCenter.forget G.carrier) ⋙
      MonoidalLeftAction.actionRight G.carrier (F.obj z)
    let P' : A.carrier ⥤ J'.carrier := (D.central.right ⋙ DrinfeldCenter.forget D.carrier) ⋙
      MonoidalRightAction.actionLeft D.carrier z ⋙ F
    have hP : IsCocontinuousLinear k P :=
      IsCocontinuousLinear.comp
        ⟨G.central.right_additive, G.central.right_linear, G.central.right_preservesColimits⟩
        ⟨(BimoduleCategory.left_actionRight (k := k) (D := D.carrier) (F.obj z)).additive,
          (BimoduleCategory.left_actionRight (k := k) (D := D.carrier) (F.obj z)).linear,
          J'.preservesColimits_left' (F.obj z)⟩
    let α : P ⟶ P' :=
      { app := fun a ↦ μₗ F (G.central.right.obj a).1 z ≫ F.map (J.centeredRight.iso a z).hom
        naturality := fun a a' f ↦ by
          change (G.central.right.map f).f ⊵ₗ F.obj z ≫ μₗ F (G.central.right.obj a').1 z ≫ _ =
            (_ ≫ _) ≫ F.map (z ⊴ᵣ (D.central.right.map f).f)
          exact ((reassoc_of% (μₗ_naturality_left F (G.central.right.map f).f z)) _).trans
            ((congrArg (_ ≫ ·) ((F.map_comp _ _).symm.trans ((congrArg F.map
              (J.centeredRight.naturality_left f z)).trans (F.map_comp _ _)))).trans
              (Category.assoc _ _ _).symm) }
    let β : P ⟶ P' :=
      { app := fun a ↦ (J'.centeredRight.iso a (F.obj z)).hom ≫ μᵣ F z (D.central.right.obj a).1
        naturality := fun a a' f ↦ by
          change (G.central.right.map f).f ⊵ₗ F.obj z ≫ _ =
            (_ ≫ _) ≫ F.map (z ⊴ᵣ (D.central.right.map f).f)
          exact ((reassoc_of% (J'.centeredRight.naturality_left f (F.obj z))) _).trans
            ((congrArg (_ ≫ ·) (μᵣ_naturality_right F z (D.central.right.map f).f)).trans
              (Category.assoc _ _ _).symm) }
    refine congrArg (fun t : P ⟶ P' ↦ t.app a) (hA hP (α := α) (β := β) ?_)
    change μₗ F (G.central.right.obj (𝟙_ A.carrier)).1 z ≫ _ = _ ≫ μᵣ F z _
    have hu := J.centeredRight.iso_unit z
    have hu' := J'.centeredRight.iso_unit (F.obj z)
    have : IsIso (η D.central.right).f :=
      (DrinfeldCenter.forget D.carrier).map_isIso (η D.central.right)
    have : IsIso (z ⊴ᵣ (η D.central.right).f) :=
      (MonoidalRightAction.actionLeft D.carrier z).map_isIso _
    have : IsIso (F.map (z ⊴ᵣ (η D.central.right).f ≫ (ρᵣ z).hom)) :=
      (F.mapIso (asIso (z ⊴ᵣ (η D.central.right).f) ≪≫ ρᵣ z)).isIso_hom
    refine (cancel_mono (F.map (z ⊴ᵣ (η D.central.right).f ≫ (ρᵣ z).hom))).1 ?_
    refine ((Category.assoc _ _ _).trans ((congrArg (fun q ↦ μₗ F _ z ≫ q)
      ((F.map_comp _ _).symm.trans ((congrArg F.map hu).trans (F.map_comp _ _)))).trans ?_)).trans
        (Category.assoc _ _ _).symm
    refine ((reassoc_of% (μₗ_naturality_left F (η G.central.right).f z)) _).symm.trans ?_
    refine (congrArg (fun q ↦ _ ≫ q) (μₗ_unitality (C := G.carrier) F z).symm).trans ?_
    refine hu'.symm.trans (congrArg (fun q ↦ _ ≫ q) ?_)
    refine (congrArg (fun q ↦ _ ≫ q) (μᵣ_unitality (C := D.carrier) F z)).trans ?_
    refine ((reassoc_of% (μᵣ_naturality_right F z (η D.central.right).f)) _).trans ?_
    exact congrArg (fun q ↦ _ ≫ q) (F.map_comp _ _).symm
  · exact inferInstanceAs (Φ ⋙ Φ'.asEquivalence.inverse).IsEquivalence

end BraidedDualizability.AdjointOne

end
