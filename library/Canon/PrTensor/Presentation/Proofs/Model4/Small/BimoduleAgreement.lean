import Canon.PrTensor.Presentation.Proofs.Model4.Small.CentralAgreement
import Canon.PrTensor.Centered

/-!
# Bimodule functors on compact dense subcategories

The compatibility of a cocontinuous functor with the middle associators, and with centerings,
holds everywhere as soon as it holds on compact dense subcategories.

## Main results

* `BraidedDualizability.BrTensModel.Small.middle_of_generators`
* `BraidedDualizability.BrTensModel.Small.centering_of_generators`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.OplaxLeftLinear Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace BraidedDualizability.BrTensModel.Small

attribute [local instance] Cardinal.fact_isRegular_aleph0

open PrTensor TensorCat.BimoduleCategory

variable {k : Type u} [Field k]

-- Rewriting matches composites of actions only up to unfolding the curried actions.
set_option backward.isDefEq.respectTransparency false in
/-- A left and right linear functor respects the middle associators if it does so on compact
dense subcategories. -/
theorem middle_of_generators {C D : TensCat k} {M N : BimodCatB C D} {ℬ ℰ ℰ' : Type u}
    [SmallCategory ℬ] [SmallCategory ℰ] [SmallCategory ℰ'] {j : ℬ ⥤ M.carrier}
    {e : ℰ ⥤ C.carrier} {e' : ℰ' ⥤ D.carrier} (hj : IsCompactDense j) (he : IsCompactDense e)
    (he' : IsCompactDense e') (F : M.carrier ⥤ N.carrier) [F.LeftLinear C.carrier]
    [F.RightLinear D.carrier] [PreservesColimitsOfSize.{u, u} F]
    (h : ∀ a b a',
      F.map (middleAssocIso (e.obj a) (j.obj b) (e'.obj a')).hom ≫
          δₗ F (e.obj a) (j.obj b ⊙ᵣ e'.obj a') ≫ (e.obj a ⊴ₗ δᵣ F (j.obj b) (e'.obj a')) =
        δᵣ F (e.obj a ⊙ₗ j.obj b) (e'.obj a') ≫ (δₗ F (e.obj a) (j.obj b) ⊵ᵣ e'.obj a') ≫
          (middleAssocIso (e.obj a) (F.obj (j.obj b)) (e'.obj a')).hom)
    (c : C.carrier) (m : M.carrier) (d : D.carrier) :
    F.map (middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ F m d) =
      δᵣ F (c ⊙ₗ m) d ≫ (δₗ F c m ⊵ᵣ d) ≫ (middleAssocIso c (F.obj m) d).hom := by
  let Al := MonoidalLeftAction.curriedAction C.carrier M.carrier
  let Al' := MonoidalLeftAction.curriedAction C.carrier N.carrier
  let Ar := MonoidalRightAction.curriedAction D.carrier M.carrier
  let Ar' := MonoidalRightAction.curriedAction D.carrier N.carrier
  have natm {c : C.carrier} {d : D.carrier} {x y : M.carrier} (g : x ⟶ y) :
      ((c ⊴ₗ g) ⊵ᵣ d) ≫ (middleAssocIso c y d).hom =
        (middleAssocIso c x d).hom ≫ (c ⊴ₗ (g ⊵ᵣ d)) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)
  have natm' {c : C.carrier} {d : D.carrier} {x y : N.carrier} (g : x ⟶ y) :
      ((c ⊴ₗ g) ⊵ᵣ d) ≫ (middleAssocIso c y d).hom =
        (middleAssocIso c x d).hom ≫ (c ⊴ₗ (g ⊵ᵣ d)) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      middleAssocIso_hom_naturality (𝟙 c) g (𝟙 d)
  have natc {c c' : C.carrier} {d : D.carrier} (f : c ⟶ c') (x : M.carrier) :
      ((f ⊵ₗ x) ⊵ᵣ d) ≫ (middleAssocIso c' x d).hom =
        (middleAssocIso c x d).hom ≫ (f ⊵ₗ (x ⊙ᵣ d)) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      middleAssocIso_hom_naturality f (𝟙 x) (𝟙 d)
  have natc' {c c' : C.carrier} {d : D.carrier} (f : c ⟶ c') (x : N.carrier) :
      ((f ⊵ₗ x) ⊵ᵣ d) ≫ (middleAssocIso c' x d).hom =
        (middleAssocIso c x d).hom ≫ (f ⊵ₗ (x ⊙ᵣ d)) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      middleAssocIso_hom_naturality f (𝟙 x) (𝟙 d)
  have natd {c : C.carrier} {d d' : D.carrier} (f : d ⟶ d') (x : M.carrier) :
      ((c ⊙ₗ x) ⊴ᵣ f) ≫ (middleAssocIso c x d').hom =
        (middleAssocIso c x d).hom ≫ (c ⊴ₗ (x ⊴ᵣ f)) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      middleAssocIso_hom_naturality (𝟙 c) (𝟙 x) f
  have natd' {c : C.carrier} {d d' : D.carrier} (f : d ⟶ d') (x : N.carrier) :
      ((c ⊙ₗ x) ⊴ᵣ f) ≫ (middleAssocIso c x d').hom =
        (middleAssocIso c x d).hom ≫ (c ⊴ₗ (x ⊴ᵣ f)) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      middleAssocIso_hom_naturality (𝟙 c) (𝟙 x) f
  have step₁ (a : ℰ) (a' : ℰ') (m : M.carrier) :
      F.map (middleAssocIso (e.obj a) m (e'.obj a')).hom ≫ δₗ F (e.obj a) (m ⊙ᵣ e'.obj a') ≫
          (e.obj a ⊴ₗ δᵣ F m (e'.obj a')) =
        δᵣ F (e.obj a ⊙ₗ m) (e'.obj a') ≫ (δₗ F (e.obj a) m ⊵ᵣ e'.obj a') ≫
          (middleAssocIso (e.obj a) (F.obj m) (e'.obj a')).hom := by
    have := (M.leftAction_bilinear.1 (e.obj a)).2.2
    have := (M.rightAction_bilinear.1 (e'.obj a')).2.2
    have : PreservesColimitsOfSize.{u, u} (Al.obj (e.obj a) ⋙ Ar.obj (e'.obj a') ⋙ F) :=
      inferInstance
    have : PreservesFilteredColimitsOfSize.{u, u} (Al.obj (e.obj a) ⋙ Ar.obj (e'.obj a') ⋙ F) :=
      ⟨fun J _ _ ↦ inferInstance⟩
    refine family_ext hj (Al.obj (e.obj a) ⋙ Ar.obj (e'.obj a') ⋙ F)
      (F ⋙ Ar'.obj (e'.obj a') ⋙ Al'.obj (e.obj a))
      (fun m ↦ F.map (middleAssocIso (e.obj a) m (e'.obj a')).hom ≫
        δₗ F (e.obj a) (m ⊙ᵣ e'.obj a') ≫ (e.obj a ⊴ₗ δᵣ F m (e'.obj a')))
      (fun m ↦ δᵣ F (e.obj a ⊙ₗ m) (e'.obj a') ≫ (δₗ F (e.obj a) m ⊵ᵣ e'.obj a') ≫
        (middleAssocIso (e.obj a) (F.obj m) (e'.obj a')).hom)
      (fun {x y} g ↦ ?_) (fun {x y} g ↦ ?_) (fun b ↦ h a b a') m
    · change F.map ((e.obj a ⊴ₗ g) ⊵ᵣ e'.obj a') ≫ _ =
        _ ≫ (e.obj a ⊴ₗ (F.map g ⊵ᵣ e'.obj a'))
      rw [← F.map_comp_assoc, natm, F.map_comp_assoc, δₗ_naturality_right_assoc,
        ← MonoidalLeftAction.actionHomRight_comp, δᵣ_naturality_left,
        MonoidalLeftAction.actionHomRight_comp]
      simp only [Category.assoc]
    · change F.map ((e.obj a ⊴ₗ g) ⊵ᵣ e'.obj a') ≫ _ =
        _ ≫ (e.obj a ⊴ₗ (F.map g ⊵ᵣ e'.obj a'))
      rw [δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
        δₗ_naturality_right, MonoidalRightAction.comp_actionHomLeft_assoc, natm']
      simp only [Category.assoc]
  have step₂ (a' : ℰ') (c : C.carrier) (m : M.carrier) :
      F.map (middleAssocIso c m (e'.obj a')).hom ≫ δₗ F c (m ⊙ᵣ e'.obj a') ≫
          (c ⊴ₗ δᵣ F m (e'.obj a')) =
        δᵣ F (c ⊙ₗ m) (e'.obj a') ≫ (δₗ F c m ⊵ᵣ e'.obj a') ≫
          (middleAssocIso c (F.obj m) (e'.obj a')).hom := by
    have := (M.leftAction_bilinear.2 m).2.2
    have := (M.rightAction_bilinear.1 (e'.obj a')).2.2
    have : PreservesColimitsOfSize.{u, u} (Al.flip.obj m ⋙ Ar.obj (e'.obj a') ⋙ F) :=
      inferInstance
    have : PreservesFilteredColimitsOfSize.{u, u} (Al.flip.obj m ⋙ Ar.obj (e'.obj a') ⋙ F) :=
      ⟨fun J _ _ ↦ inferInstance⟩
    refine family_ext he (Al.flip.obj m ⋙ Ar.obj (e'.obj a') ⋙ F)
      (Al'.flip.obj (F.obj m ⊙ᵣ e'.obj a'))
      (fun c ↦ F.map (middleAssocIso c m (e'.obj a')).hom ≫ δₗ F c (m ⊙ᵣ e'.obj a') ≫
        (c ⊴ₗ δᵣ F m (e'.obj a')))
      (fun c ↦ δᵣ F (c ⊙ₗ m) (e'.obj a') ≫ (δₗ F c m ⊵ᵣ e'.obj a') ≫
        (middleAssocIso c (F.obj m) (e'.obj a')).hom)
      (fun {x y} g ↦ ?_) (fun {x y} g ↦ ?_) (fun a ↦ step₁ a a' m) c
    · change F.map ((g ⊵ₗ m) ⊵ᵣ e'.obj a') ≫ _ = _ ≫ (g ⊵ₗ (F.obj m ⊙ᵣ e'.obj a'))
      rw [← F.map_comp_assoc, natc, F.map_comp_assoc, δₗ_naturality_left_assoc,
        ← MonoidalLeftAction.action_exchange]
      simp only [Category.assoc]
    · change F.map ((g ⊵ₗ m) ⊵ᵣ e'.obj a') ≫ _ = _ ≫ (g ⊵ₗ (F.obj m ⊙ᵣ e'.obj a'))
      rw [δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
        δₗ_naturality_left, MonoidalRightAction.comp_actionHomLeft_assoc, natc']
      simp only [Category.assoc]
  have := (M.rightAction_bilinear.2 (c ⊙ₗ m)).2.2
  have : PreservesColimitsOfSize.{u, u} (Ar.flip.obj (c ⊙ₗ m) ⋙ F) := inferInstance
  have : PreservesFilteredColimitsOfSize.{u, u} (Ar.flip.obj (c ⊙ₗ m) ⋙ F) :=
    ⟨fun J _ _ ↦ inferInstance⟩
  refine family_ext he' (Ar.flip.obj (c ⊙ₗ m) ⋙ F) (Ar'.flip.obj (F.obj m) ⋙ Al'.obj c)
    (fun d ↦ F.map (middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ F m d))
    (fun d ↦ δᵣ F (c ⊙ₗ m) d ≫ (δₗ F c m ⊵ᵣ d) ≫ (middleAssocIso c (F.obj m) d).hom)
    (fun {x y} g ↦ ?_) (fun {x y} g ↦ ?_) (fun a' ↦ step₂ a' c m) d
  · change F.map ((c ⊙ₗ m) ⊴ᵣ g) ≫ _ = _ ≫ (c ⊴ₗ (F.obj m ⊴ᵣ g))
    rw [← F.map_comp_assoc, natd, F.map_comp_assoc, δₗ_naturality_right_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, δᵣ_naturality_right,
      MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  · change F.map ((c ⊙ₗ m) ⊴ᵣ g) ≫ _ = _ ≫ (c ⊴ₗ (F.obj m ⊴ᵣ g))
    rw [δᵣ_naturality_right_assoc, MonoidalRightAction.action_exchange_assoc, natd']
    simp only [Category.assoc]

variable {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D}

-- Rewriting matches composites of actions only up to unfolding the curried actions.
set_option backward.isDefEq.respectTransparency false in
/-- A bimodule functor commutes with centerings if it does so on compact dense subcategories. -/
theorem centering_of_generators {ℬ a b : Type u} [SmallCategory ℬ] [SmallCategory a]
    [SmallCategory b] {j : ℬ ⥤ M.carrier} {jA : a ⥤ A.carrier} {jB : b ⥤ B.bop.carrier}
    (hj : IsCompactDense j) (hjA : IsCompactDense jA) (hjB : IsCompactDense jB)
    (F : M.carrier ⥤ N.carrier) [F.LeftLinear C.carrier] [F.RightLinear D.carrier]
    [PreservesColimitsOfSize.{u, u} F]
    (h : ∀ x y t, F.map (M.centering (jA.obj x, jB.obj y) (j.obj t)).hom ≫
        δᵣ F (j.obj t) (D.functor.obj (jA.obj x, jB.obj y)).1 =
      δₗ F (C.functor.obj (jA.obj x, jB.obj y)).1 (j.obj t) ≫
        (N.centering (jA.obj x, jB.obj y) (F.obj (j.obj t))).hom)
    (p : A.carrier × B.bop.carrier) (m : M.carrier) :
    F.map (M.centering p m).hom ≫ δᵣ F m (D.functor.obj p).1 =
      δₗ F (C.functor.obj p).1 m ≫ (N.centering p (F.obj m)).hom := by
  let Al := MonoidalLeftAction.curriedAction C.carrier M.carrier
  let Al' := MonoidalLeftAction.curriedAction C.carrier N.carrier
  let Ar' := MonoidalRightAction.curriedAction D.carrier N.carrier
  have natM {p p' : A.carrier × B.bop.carrier} (f : p ⟶ p') (x : M.carrier) :
      ((C.functor.map f).f ⊵ₗ x) ≫ (M.centering p' x).hom =
        (M.centering p x).hom ≫ (x ⊴ᵣ (D.functor.map f).f) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      M.centering_naturality f (𝟙 x)
  have natN {p p' : A.carrier × B.bop.carrier} (f : p ⟶ p') (x : N.carrier) :
      ((C.functor.map f).f ⊵ₗ x) ≫ (N.centering p' x).hom =
        (N.centering p x).hom ≫ (x ⊴ᵣ (D.functor.map f).f) := by
    simpa [MonoidalLeftAction.actionHom_def, MonoidalRightAction.actionHom_def] using
      N.centering_naturality f (𝟙 x)
  have step (x : a) (y : b) (m : M.carrier) :
      F.map (M.centering (jA.obj x, jB.obj y) m).hom ≫
          δᵣ F m (D.functor.obj (jA.obj x, jB.obj y)).1 =
        δₗ F (C.functor.obj (jA.obj x, jB.obj y)).1 m ≫
          (N.centering (jA.obj x, jB.obj y) (F.obj m)).hom := by
    let p : A.carrier × B.bop.carrier := (jA.obj x, jB.obj y)
    have := (M.toBimodCatB.leftAction_bilinear.1 (C.functor.obj p).1).2.2
    have : PreservesColimitsOfSize.{u, u} (Al.obj (C.functor.obj p).1 ⋙ F) := inferInstance
    have : PreservesFilteredColimitsOfSize.{u, u} (Al.obj (C.functor.obj p).1 ⋙ F) :=
      ⟨fun J _ _ ↦ inferInstance⟩
    refine family_ext hj (Al.obj (C.functor.obj p).1 ⋙ F) (F ⋙ Ar'.obj (D.functor.obj p).1)
      (fun m ↦ F.map (M.centering p m).hom ≫ δᵣ F m (D.functor.obj p).1)
      (fun m ↦ δₗ F (C.functor.obj p).1 m ≫ (N.centering p (F.obj m)).hom)
      (fun {u v} g ↦ ?_) (fun {u v} g ↦ ?_) (fun t ↦ h x y t) m
    · change F.map ((C.functor.obj p).1 ⊴ₗ g) ≫ _ = _ ≫ (F.map g ⊵ᵣ (D.functor.obj p).1)
      rw [← F.map_comp_assoc, CenteredBimod.actionHomRight_comp_centering, F.map_comp_assoc,
        δᵣ_naturality_left, Category.assoc]
    · change F.map ((C.functor.obj p).1 ⊴ₗ g) ≫ _ = _ ≫ (F.map g ⊵ᵣ (D.functor.obj p).1)
      rw [δₗ_naturality_right_assoc, CenteredBimod.actionHomRight_comp_centering, Category.assoc]
  let K : A.carrier × B.bop.carrier ⥤ N.carrier :=
    (C.functor ⋙ Center.forget C.carrier) ⋙ Al.flip.obj m ⋙ F
  let K' : A.carrier × B.bop.carrier ⥤ N.carrier :=
    (D.functor ⋙ Center.forget D.carrier) ⋙ Ar'.flip.obj (F.obj m)
  let l : K ⟶ K' :=
    { app := fun p ↦ F.map (M.centering p m).hom ≫ δᵣ F m (D.functor.obj p).1
      naturality := fun p p' f ↦ by
        change F.map ((C.functor.map f).f ⊵ₗ m) ≫ _ = _ ≫ (F.obj m ⊴ᵣ (D.functor.map f).f)
        rw [← F.map_comp_assoc, natM, F.map_comp_assoc, δᵣ_naturality_right, Category.assoc] }
  let r : K ⟶ K' :=
    { app := fun p ↦ δₗ F (C.functor.obj p).1 m ≫ (N.centering p (F.obj m)).hom
      naturality := fun p p' f ↦ by
        change F.map ((C.functor.map f).f ⊵ₗ m) ≫ _ = _ ≫ (F.obj m ⊴ᵣ (D.functor.map f).f)
        rw [δₗ_naturality_left_assoc, natN, Category.assoc] }
  have := (M.toBimodCatB.leftAction_bilinear.2 m).2.2
  have : PreservesColimitsOfSize.{u, u} (Al.flip.obj m ⋙ F) := inferInstance
  refine natTrans_ext₂ hjA hjB (α := l) (β := r) (fun x ↦ ?_) (fun y ↦ ?_)
    (fun x y ↦ step x y m) p
  · have := (C.isCocontinuousBilinear.1 x).2.2
    exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
      ((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).obj x ⋙ Al.flip.obj m ⋙ F))
  · have := (C.isCocontinuousBilinear.2 y).2.2
    exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
      ((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).flip.obj y ⋙
        Al.flip.obj m ⋙ F))

end BraidedDualizability.BrTensModel.Small
