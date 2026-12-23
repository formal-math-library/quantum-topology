/-
Bimodules with a common left module category over a composite are equivalent.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Restriction
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Restrict.Unrestrict
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Equivalence
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Exchange
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Induced.Vertical

/-!
# Uniqueness of restrictions

* `BraidedDualizability.AdjointOne.areEquivalent_of_restriction`: two centred bimodules that
  restrict the same left module category are equivalent, when transformations out of cocontinuous
  functors on the second base are determined at the unit.
-/

noncomputable section

open CategoryTheory MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u v₁ v₂ v₃ u₁ u₂ u₃ u₄

section Reflected

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {Z : Type u₂} [Category.{v₂} Z] {Z' : Type u₃} [Category.{v₂} Z']
  {N : Type u₄} [Category.{v₃} N] [MonoidalLeftAction X N]
  {Φ : Z ⥤ N} {Φ' : Z' ⥤ N} {F : Z ⥤ Z'} (θ : F ⋙ Φ' ≅ Φ)

/-- The comparisons of `Φ'` followed by a comparison of `F` are those of `Φ`. -/
def IsReflected {p : X} {a : Z → Z} {a' : Z' → Z'}
    (ν : ∀ z, p ⊙ₗ Φ.obj z ⟶ Φ.obj (a z)) (ν' : ∀ z, p ⊙ₗ Φ'.obj z ⟶ Φ'.obj (a' z))
    (J : ∀ z, a' (F.obj z) ⟶ F.obj (a z)) : Prop :=
  ∀ z, p ⊴ₗ θ.hom.app z ≫ ν z = ν' (F.obj z) ≫ Φ'.map (J z) ≫ θ.hom.app (a z)

variable {θ}

namespace IsReflected

/-- Reflected comparisons at two objects give one at their tensor product. -/
theorem tensor {p q : X} {a : Z → Z} {A' : Z' ⥤ Z'} {b : Z → Z} {b' : Z' → Z'}
    {ν : ∀ z, p ⊙ₗ Φ.obj z ⟶ Φ.obj (a z)} {ν' : ∀ z, p ⊙ₗ Φ'.obj z ⟶ Φ'.obj (A'.obj z)}
    {J : ∀ z, A'.obj (F.obj z) ⟶ F.obj (a z)}
    {ρ : ∀ z, q ⊙ₗ Φ.obj z ⟶ Φ.obj (b z)} {ρ' : ∀ z, q ⊙ₗ Φ'.obj z ⟶ Φ'.obj (b' z)}
    {J' : ∀ z, b' (F.obj z) ⟶ F.obj (b z)}
    (h : IsReflected θ ν ν' J) (h' : IsReflected θ ρ ρ' J')
    (hν : ∀ {z z' : Z'} (f : z ⟶ z'), p ⊴ₗ Φ'.map f ≫ ν' z' = ν' z ≫ Φ'.map (A'.map f)) :
    IsReflected θ (a := fun z ↦ a (b z)) (a' := fun z ↦ A'.obj (b' z))
      (fun z ↦ (αₗ p q (Φ.obj z)).hom ≫ p ⊴ₗ ρ z ≫ ν (b z))
      (fun z ↦ (αₗ p q (Φ'.obj z)).hom ≫ p ⊴ₗ ρ' z ≫ ν' (b' z))
      (fun z ↦ A'.map (J' z) ≫ J (b z)) := fun z ↦ by
  simp only [MonoidalLeftAction.tensor_actionHomRight, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc, h' z, MonoidalLeftAction.actionHomRight_comp,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    Category.assoc, h (b z), reassoc_of% hν, Functor.map_comp_assoc]
  rfl

/-- A morphism read in the same way by `Φ` and by `Φ'` commutes with reflected comparisons. -/
theorem comp_map [Φ'.Faithful] {p q : X} {a b : Z → Z} {a' b' : Z' → Z'}
    {ν : ∀ z, p ⊙ₗ Φ.obj z ⟶ Φ.obj (a z)} {ν' : ∀ z, p ⊙ₗ Φ'.obj z ⟶ Φ'.obj (a' z)}
    {J : ∀ z, a' (F.obj z) ⟶ F.obj (a z)}
    {ρ : ∀ z, q ⊙ₗ Φ.obj z ⟶ Φ.obj (b z)} {ρ' : ∀ z, q ⊙ₗ Φ'.obj z ⟶ Φ'.obj (b' z)}
    {J' : ∀ z, b' (F.obj z) ⟶ F.obj (b z)}
    (h : IsReflected θ ν ν' J) (h' : IsReflected θ ρ ρ' J') (hν : ∀ z, IsIso (ν' z))
    {u : p ⟶ q} {w : ∀ z, a z ⟶ b z} {w' : ∀ z, a' z ⟶ b' z}
    (hu : ∀ z, u ⊵ₗ Φ.obj z ≫ ρ z = ν z ≫ Φ.map (w z))
    (hu' : ∀ z, u ⊵ₗ Φ'.obj z ≫ ρ' z = ν' z ≫ Φ'.map (w' z)) (z : Z) :
    J z ≫ F.map (w z) = w' (F.obj z) ≫ J' z := by
  apply Φ'.map_injective
  rw [← cancel_epi (ν' (F.obj z)), ← cancel_mono (θ.hom.app (b z))]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% (hu' (F.obj z))]
  have hθ : Φ'.map (F.map (w z)) ≫ θ.hom.app (b z) = θ.hom.app (a z) ≫ Φ.map (w z) :=
    θ.hom.naturality (w z)
  rw [hθ, ← reassoc_of% (h z), ← hu z, ← h' z, MonoidalLeftAction.action_exchange_assoc]

end IsReflected

end Reflected

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {Z : Type u} [Category.{v} Z]
  {Z' : Type u} [Category.{v} Z'] {N : Type u} [Category.{v} N]
  [MonoidalLeftAction C Z] [MonoidalLeftAction C Z'] [MonoidalLeftAction C N]
  (Φ : Z ⥤ N) (Φ' : Z' ⥤ N) [Φ'.IsEquivalence]

/-- The isomorphism from `Φ` followed by the inverse of `Φ'` and `Φ'` to `Φ`. -/
def compInverseIso : (Φ ⋙ Φ'.asEquivalence.inverse) ⋙ Φ' ≅ Φ :=
  NatIso.ofComponents (fun z ↦ Φ'.asEquivalence.counitIso.app (Φ.obj z))
    fun f ↦ Φ'.asEquivalence.counit.naturality (Φ.map f)

/-- A linear functor followed by the inverse of a linear equivalence is linear, compatibly with
the counit. -/
theorem exists_leftLinear_reflected (hΦ : Φ.LeftLinear C) (hΦ' : Φ'.LeftLinear C) :
    ∃ μ : (Φ ⋙ Φ'.asEquivalence.inverse).LeftLinear C, ∀ c : C,
      letI := μ
      IsReflected (compInverseIso Φ Φ') (a := fun z ↦ c ⊙ₗ z) (a' := fun z ↦ c ⊙ₗ z)
        (fun z ↦ μₗ Φ c z) (fun z ↦ μₗ Φ' c z)
        (fun z ↦ μₗ (Φ ⋙ Φ'.asEquivalence.inverse) c z) := by
  let := hΦ
  let : Φ'.asEquivalence.functor.LeftLinear C := hΦ'
  let := TensorCat.inverseLeftLinear (C := C) Φ'.asEquivalence
  refine ⟨TensorCat.leftLinearComp Φ Φ'.asEquivalence.inverse, fun c z ↦ ?_⟩
  let e := Φ'.asEquivalence
  change c ⊴ₗ e.counit.app (Φ.obj z) ≫ μₗ Φ c z = μₗ e.functor c (e.inverse.obj (Φ.obj z)) ≫
    e.functor.map (TensorCat.inverseμₗ e c (Φ.obj z) ≫ e.inverse.map (μₗ Φ c z)) ≫
      e.counit.app (Φ.obj (c ⊙ₗ z))
  rw [e.functor.map_comp, TensorCat.map_inverseμₗ]
  simp only [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc]
  have h : e.functor.map (e.inverse.map (μₗ Φ c z)) ≫ e.counit.app (Φ.obj (c ⊙ₗ z)) =
      e.counit.app (c ⊙ₗ Φ.obj z) ≫ μₗ Φ c z := e.counit.naturality (μₗ Φ c z)
  rw [h, Iso.inv_hom_id_app_assoc]

end Linear

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

variable {k : Type w} [CommRing k] {A B : BraidedTensorCat.{w, v, u} k}
  {C D : CentralAlgebra A B} {G : CentralAlgebra B A} {K : CentralAlgebra B B}
  {h : CentralAlgebra.MopPairing C G} {γ : CentralAlgebraComposition G D K}
  {J J' : CenteredBimodule D C}
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction K.carrier N]

/-- Centred bimodules restricting the same left module category are equivalent. -/
theorem areEquivalent_of_restriction [h.functor.IsEquivalence]
    (hB : ∀ {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] {P P' : B.carrier ⥤ L},
      IsCocontinuousLinear k P → ∀ {α β : P ⟶ P'}, α.app (𝟙_ _) = β.app (𝟙_ _) → α = β)
    (r : Restriction h γ J N) (r' : Restriction h γ J' N) : J.AreEquivalent J' := by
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
  let _ := restrictLeftAction h.functor J.carrier
  let _ := restrictLeftAction h.functor J'.carrier
  let _ := restrictLeftAction (inclLeft G.carrier D.carrier ⋙ γ.proj) N
  let _ := restrictLeftAction (inclRight G.carrier D.carrier ⋙ γ.proj) N
  obtain ⟨μg, hg⟩ := exists_leftLinear_reflected Φ Φ' r.fstLinear r'.fstLinear
  obtain ⟨μd, hd⟩ := exists_leftLinear_reflected Φ Φ' r.sndLinear r'.sndLinear
  obtain ⟨μm, hm⟩ := exists_leftLinear_of_restrict (H := F) h.functor μg
  obtain ⟨μr, hr⟩ := exists_rightLinear_of_leftLinear_mop μm
  let _ := r.fstLinear
  let _ := r.sndLinear
  let _ := r'.fstLinear
  let _ := r'.sndLinear
  let _ : F.LeftLinear G.carrier := μg
  let _ : F.LeftLinear D.carrier := μd
  let _ : F.RightLinear C.carrier := μr
  -- on images of the pairing, the comparison on the right is that of the other factor
  have hright : ∀ (g : G.carrier) (z : J.carrier),
      μᵣ F z (h.functor.obj g).unmop = μₗ F g z := fun g z ↦
    (hr (h.functor.obj g).unmop z).trans (hm g z)
  let mid (M : CenteredBimodule D C) (d : D.carrier) (c : C.carrier) (z : M.carrier) :=
    (BimoduleCategory.middle k d z c).hom
  have key : ∀ (g : G.carrier) (d : D.carrier) (z : J.carrier),
      μₗ F d z ⊵ᵣ (h.functor.obj g).unmop ≫ μᵣ F (d ⊙ₗ z) (h.functor.obj g).unmop ≫
          F.map (mid J d (h.functor.obj g).unmop z) =
        mid J' d (h.functor.obj g).unmop (F.obj z) ≫
          d ⊴ₗ μᵣ F z (h.functor.obj g).unmop ≫ μₗ F d (z ⊙ᵣ (h.functor.obj g).unmop) := by
    intro g d z
    rw [hright, hright]
    refine (Category.assoc _ _ _).symm.trans ?_
    have Hg : IsReflected (X := K.carrier) (p := γ.proj.obj (g, 𝟙_ D.carrier))
        (compInverseIso Φ Φ') (a := fun x : J.carrier ↦ g ⊙ₗ x)
        (a' := (MonoidalLeftAction.actionLeft J'.carrier g).obj)
        (fun x ↦ μₗ Φ g x) (fun x ↦ μₗ Φ' g x) (fun x ↦ μₗ F g x) := hg g
    have Hd : IsReflected (X := K.carrier) (p := γ.proj.obj (𝟙_ G.carrier, d))
        (compInverseIso Φ Φ') (a := fun x : J.carrier ↦ d ⊙ₗ x)
        (a' := (MonoidalLeftAction.actionLeft J'.carrier d).obj)
        (fun x ↦ μₗ Φ d x) (fun x ↦ μₗ Φ' d x) (fun x ↦ μₗ F d x) := hd d
    refine IsReflected.comp_map
      (IsReflected.tensor (A' := MonoidalLeftAction.actionLeft J'.carrier g) Hg Hd
        (fun f ↦ μₗ_naturality_right Φ' g f))
      (IsReflected.tensor (A' := MonoidalLeftAction.actionLeft J'.carrier d) Hd Hg
        (fun f ↦ μₗ_naturality_right Φ' d f))
      (fun x ↦ IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso'
        ((MonoidalLeftAction.actionLeft N (γ.proj.obj (g, 𝟙_ D.carrier))).mapIso
          (Functor.LeftLinear.μₗIso Φ' d x)).isIso_hom
        (Functor.LeftLinear.μₗIso Φ' g (d ⊙ₗ x : J'.carrier)).isIso_hom))
      (u := (factorExchange γ g d).hom)
      (w := fun x ↦ mid J d (h.functor.obj g).unmop x)
      (w' := fun x ↦ mid J' d (h.functor.obj g).unmop x) (fun x ↦ ?_) (fun x ↦ ?_) z
    · refine (Eq.symm ((congrArg (_ ≫ ·) (r.exchange g d x)).trans
        (Iso.hom_inv_id_assoc _ _))).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    · refine (Eq.symm ((congrArg (_ ≫ ·) (r'.exchange g d x)).trans
        (Iso.hom_inv_id_assoc _ _))).trans ?_
      exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  let T : BimoduleFunctor k D.carrier C.carrier J.carrier J'.carrier :=
    { toFunctor := F
      rightExactLinear := hF.isRightExactLinear
      leftLinear := μd
      rightLinear := μr
      μ_middle := fun d z c ↦ by
        let g := h.functor.asEquivalence.inverse.obj (mop c)
        let f : (h.functor.obj g).unmop ⟶ c :=
          ((h.functor.asEquivalence.counitIso.app (mop c)).unmop).hom
        change μₗ F d z ⊵ᵣ c ≫ μᵣ F (d ⊙ₗ z) c ≫ F.map (mid J d c z) =
          mid J' d c (F.obj z) ≫ d ⊴ₗ μᵣ F z c ≫ μₗ F d (z ⊙ᵣ c)
        have hf : IsIso f := ((h.functor.asEquivalence.counitIso.app (mop c)).unmop).isIso_hom
        have : IsIso ((d ⊙ₗ F.obj z) ⊴ᵣ f) :=
          (MonoidalRightAction.actionLeft C.carrier (d ⊙ₗ F.obj z)).map_isIso f
        rw [← cancel_epi ((d ⊙ₗ F.obj z) ⊴ᵣ f)]
        have h₁ : (d ⊙ₗ z) ⊴ᵣ f ≫ mid J d c z =
            mid J d _ z ≫ d ⊴ₗ (z ⊴ᵣ f) := BimoduleCategory.middle_naturality_right d z f
        have h₂ : (d ⊙ₗ F.obj z) ⊴ᵣ f ≫ mid J' d c (F.obj z) =
            mid J' d _ (F.obj z) ≫ d ⊴ₗ (F.obj z ⊴ᵣ f) :=
          BimoduleCategory.middle_naturality_right d (F.obj z) f
        rw [reassoc_of% h₂, MonoidalRightAction.action_exchange_assoc,
          reassoc_of% (μᵣ_naturality_right F (d ⊙ₗ z) f), ← F.map_comp, h₁, F.map_comp,
          reassoc_of% (key g d z), ← MonoidalLeftAction.actionHomRight_comp_assoc d,
          μᵣ_naturality_right, MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_naturality_right] }
  refine ⟨{ functor := T, preservesColimits := hF.preservesColimits,
            centered_left := fun a z ↦ ?_, centered_right := fun b z ↦ ?_ }, ?_⟩
  · change μₗ F (D.leftFunctor.obj a) z ≫ F.map (J.centeredLeft.iso a z).hom =
      (J'.centeredLeft.iso a (F.obj z)).hom ≫ μᵣ F z (C.central.left.obj a).1
    let ρ : (h.functor.obj (G.rightFunctor.obj a)).unmop ⟶ (C.central.left.obj a).1 :=
      (h.rightIso.hom.app a).unmop
    have : IsIso ρ := ((h.rightIso.app a).unmop).isIso_hom
    have Hg : IsReflected (X := K.carrier) (p := γ.proj.obj (G.rightFunctor.obj a, 𝟙_ D.carrier))
        (compInverseIso Φ Φ') (a := fun x : J.carrier ↦ G.rightFunctor.obj a ⊙ₗ x)
        (a' := fun x : J'.carrier ↦ G.rightFunctor.obj a ⊙ₗ x)
        (fun x ↦ μₗ Φ (G.rightFunctor.obj a) x) (fun x ↦ μₗ Φ' (G.rightFunctor.obj a) x)
        (fun x ↦ μₗ F (G.rightFunctor.obj a) x) := hg _
    have Hd : IsReflected (X := K.carrier) (p := γ.proj.obj (𝟙_ G.carrier, D.leftFunctor.obj a))
        (compInverseIso Φ Φ') (a := fun x : J.carrier ↦ D.leftFunctor.obj a ⊙ₗ x)
        (a' := fun x : J'.carrier ↦ D.leftFunctor.obj a ⊙ₗ x)
        (fun x ↦ μₗ Φ (D.leftFunctor.obj a) x) (fun x ↦ μₗ Φ' (D.leftFunctor.obj a) x)
        (fun x ↦ μₗ F (D.leftFunctor.obj a) x) := hd _
    have e := IsReflected.comp_map (u := γ.middle.hom.app a) Hg Hd
      (fun x ↦ (Functor.LeftLinear.μₗIso Φ' (G.rightFunctor.obj a) x).isIso_hom)
      (w := fun x ↦ x ⊴ᵣ ρ ≫ (J.centeredLeft.iso a x).inv)
      (w' := fun x ↦ x ⊴ᵣ ρ ≫ (J'.centeredLeft.iso a x).inv)
      (fun x ↦ r.middle a x) (fun x ↦ r'.middle a x) z
    rw [← hright] at e
    have n := μᵣ_naturality_right F z ρ
    have e' : F.obj z ⊴ᵣ ρ ≫ μᵣ F z (C.central.left.obj a).1 ≫
          F.map (J.centeredLeft.iso a z).inv =
        F.obj z ⊴ᵣ ρ ≫ (J'.centeredLeft.iso a (F.obj z)).inv ≫
          μₗ F (D.leftFunctor.obj a) z := by
      rw [reassoc_of% n, ← F.map_comp]
      exact e.trans (Category.assoc _ _ _)
    have : IsIso (F.obj z ⊴ᵣ ρ) :=
      (MonoidalRightAction.actionLeft C.carrier (F.obj z)).map_isIso ρ
    have e'' := (cancel_epi (F.obj z ⊴ᵣ ρ)).1 e'
    refine (Iso.hom_inv_id_assoc (J'.centeredLeft.iso a (F.obj z)) _).symm.trans
      (congrArg (fun q ↦ (J'.centeredLeft.iso a (F.obj z)).hom ≫ q) ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (fun q ↦ q ≫ _) e''.symm)).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (fun q ↦ μᵣ F z _ ≫ q)
      (Iso.map_inv_hom_id (J.centeredLeft.iso a z) F)).trans (Category.comp_id _))
  · let P : B.carrier ⥤ J'.carrier := (D.central.right ⋙ DrinfeldCenter.forget D.carrier) ⋙
      MonoidalLeftAction.actionRight D.carrier (F.obj z)
    let P' : B.carrier ⥤ J'.carrier := (C.central.right ⋙ DrinfeldCenter.forget C.carrier) ⋙
      MonoidalRightAction.actionLeft C.carrier z ⋙ F
    have hP : IsCocontinuousLinear k P :=
      IsCocontinuousLinear.comp
        ⟨D.central.right_additive, D.central.right_linear, D.central.right_preservesColimits⟩
        ⟨(BimoduleCategory.left_actionRight (k := k) (D := C.carrier) (F.obj z)).additive,
          (BimoduleCategory.left_actionRight (k := k) (D := C.carrier) (F.obj z)).linear,
          J'.preservesColimits_left' (F.obj z)⟩
    let α : P ⟶ P' :=
      { app := fun b ↦ μₗ F (D.central.right.obj b).1 z ≫ F.map (J.centeredRight.iso b z).hom
        naturality := fun b b' f ↦ by
          change (D.central.right.map f).f ⊵ₗ F.obj z ≫ μₗ F (D.central.right.obj b').1 z ≫ _ =
            (_ ≫ _) ≫ F.map (z ⊴ᵣ (C.central.right.map f).f)
          exact ((reassoc_of% (μₗ_naturality_left F (D.central.right.map f).f z)) _).trans
            ((congrArg (_ ≫ ·) ((F.map_comp _ _).symm.trans ((congrArg F.map
              (J.centeredRight.naturality_left f z)).trans (F.map_comp _ _)))).trans
              (Category.assoc _ _ _).symm) }
    let β : P ⟶ P' :=
      { app := fun b ↦ (J'.centeredRight.iso b (F.obj z)).hom ≫ μᵣ F z (C.central.right.obj b).1
        naturality := fun b b' f ↦ by
          change (D.central.right.map f).f ⊵ₗ F.obj z ≫ _ =
            (_ ≫ _) ≫ F.map (z ⊴ᵣ (C.central.right.map f).f)
          exact ((reassoc_of% (J'.centeredRight.naturality_left f (F.obj z))) _).trans
            ((congrArg (_ ≫ ·) (μᵣ_naturality_right F z (C.central.right.map f).f)).trans
              (Category.assoc _ _ _).symm) }
    refine congrArg (fun t : P ⟶ P' ↦ t.app b) (hB hP (α := α) (β := β) ?_)
    change μₗ F (D.central.right.obj (𝟙_ B.carrier)).1 z ≫ _ = _ ≫ μᵣ F z _
    have hu := J.centeredRight.iso_unit z
    have hu' := J'.centeredRight.iso_unit (F.obj z)
    have : IsIso (η C.central.right).f :=
      (DrinfeldCenter.forget C.carrier).map_isIso (η C.central.right)
    have : IsIso (z ⊴ᵣ (η C.central.right).f) :=
      (MonoidalRightAction.actionLeft C.carrier z).map_isIso _
    have : IsIso (F.map (z ⊴ᵣ (η C.central.right).f ≫ (ρᵣ z).hom)) :=
      (F.mapIso (asIso (z ⊴ᵣ (η C.central.right).f) ≪≫ ρᵣ z)).isIso_hom
    refine (cancel_mono (F.map (z ⊴ᵣ (η C.central.right).f ≫ (ρᵣ z).hom))).1 ?_
    refine ((Category.assoc _ _ _).trans ((congrArg (fun q ↦ μₗ F _ z ≫ q)
      ((F.map_comp _ _).symm.trans ((congrArg F.map hu).trans (F.map_comp _ _)))).trans ?_)).trans
        (Category.assoc _ _ _).symm
    refine ((reassoc_of% (μₗ_naturality_left F (η D.central.right).f z)) _).symm.trans ?_
    refine (congrArg (fun q ↦ _ ≫ q) (μₗ_unitality (C := D.carrier) F z).symm).trans ?_
    refine hu'.symm.trans (congrArg (fun q ↦ _ ≫ q) ?_)
    refine (congrArg (fun q ↦ _ ≫ q) (μᵣ_unitality (C := C.carrier) F z)).trans ?_
    refine ((reassoc_of% (μᵣ_naturality_right F z (η C.central.right).f)) _).trans ?_
    exact congrArg (fun q ↦ _ ≫ q) (F.map_comp _ _).symm
  · exact inferInstanceAs (Φ ⋙ Φ'.asEquivalence.inverse).IsEquivalence

end BraidedDualizability.AdjointOne

end
