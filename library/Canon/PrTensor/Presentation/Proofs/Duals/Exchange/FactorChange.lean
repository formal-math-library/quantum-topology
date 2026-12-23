import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Restriction
import Canon.Other.Proofs.Lemmas.Category.Center.TensorObject
import Canon.PrTensor.Presentation.Proofs.Duals.Exchange.Crossing

/-!
# Compositions with one factor changed along a monoidal functor

Let `γ` exhibit `T'` as the composite of `C` and `T` over `B`, let `H : W ⥤ B` be braided, and let
`F : D ⥤ T` be monoidal, with isomorphisms of the images of `W` and of `E` crossing along `F`.
Then the projection of `γ` with `F` in the second variable is a composition of `C`, restricted
along `H`, with `D`, as soon as it is universal. The same holds with the first factor changed.

## Main definitions

* `BraidedDualizability.BrTensModel.Duals.changeRightComposition`: the second factor changed.
* `BraidedDualizability.BrTensModel.Duals.changeLeftComposition`: the first factor changed.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.BrTensModel.Duals

universe u v₁ v₂ v₃ u₁ u₂ u₃

section Inverse

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The inverse of a morphism that crosses an object crosses it back. -/
theorem crossing_inv {Z Z' X : C} {f : Z ⟶ Z'} {g : Z' ⟶ Z} {κ : Z ⊗ X ⟶ X ⊗ Z}
    {κ' : Z' ⊗ X ⟶ X ⊗ Z'} (h : κ ≫ X ◁ f = f ▷ X ≫ κ') (hfg : f ≫ g = 𝟙 Z) (hgf : g ≫ f = 𝟙 Z') :
    κ' ≫ X ◁ g = g ▷ X ≫ κ := by
  have h' := g ▷ X ≫= h =≫ X ◁ g
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hfg, whiskerLeft_id,
    Category.comp_id, ← comp_whiskerRight_assoc, hgf, id_whiskerRight, Category.id_comp] at h'
  exact h'.symm

end Inverse

section Inclusions

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
  (F : D ⥤ E) [F.Monoidal]

variable (C) in
/-- The inclusion of a first factor after a change of the second. -/
noncomputable def inclLeftChangeRight :
    Canon.inclLeft C D ⋙ (𝟭 C).prod F ≅ Canon.inclLeft C E :=
  NatIso.ofComponents (fun c =>
    { hom := Prod.mkHom (𝟙 c) (η F)
      inv := Prod.mkHom (𝟙 c) (ε F)
      hom_inv_id := Prod.hom_ext (Category.comp_id _) (Functor.Monoidal.η_ε F)
      inv_hom_id := Prod.hom_ext (Category.comp_id _) (Functor.Monoidal.ε_η F) }) fun f => by
    refine Prod.hom_ext ?_ ?_ <;> simp [Canon.constUnit]

variable (C) in
/-- The inclusion of a second factor after a change of it. -/
noncomputable def inclRightChangeRight :
    Canon.inclRight C D ⋙ (𝟭 C).prod F ≅ F ⋙ Canon.inclRight C E :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine Prod.hom_ext ?_ ?_ <;> simp [Canon.constUnit]

variable (C) in
/-- The inclusion of a first factor after a change of it. -/
noncomputable def inclLeftChangeLeft :
    Canon.inclLeft D C ⋙ F.prod (𝟭 C) ≅ F ⋙ Canon.inclLeft E C :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
    refine Prod.hom_ext ?_ ?_ <;> simp [Canon.constUnit]

variable (C) in
/-- The inclusion of a second factor after a change of the first. -/
noncomputable def inclRightChangeLeft :
    Canon.inclRight D C ⋙ F.prod (𝟭 C) ≅ Canon.inclRight E C :=
  NatIso.ofComponents (fun c =>
    { hom := Prod.mkHom (η F) (𝟙 c)
      inv := Prod.mkHom (ε F) (𝟙 c)
      hom_inv_id := Prod.hom_ext (Functor.Monoidal.η_ε F) (Category.comp_id _)
      inv_hom_id := Prod.hom_ext (Functor.Monoidal.ε_η F) (Category.comp_id _) }) fun f => by
    refine Prod.hom_ext ?_ ?_ <;> simp [Canon.constUnit]

/-- The comparison of the unit carries the product of two units to their product. -/
theorem μ_map_leftUnitor_η :
    (μ F (𝟙_ D) (𝟙_ D) ≫ F.map (λ_ (𝟙_ D)).hom) ≫ η F = (η F ⊗ₘ η F) ≫ (λ_ (𝟙_ E)).hom := by
  rw [tensorHom_def, Category.assoc _ (_ ◁ η F), leftUnitor_naturality,
    Functor.LaxMonoidal.left_unitality]
  simp [← comp_whiskerRight_assoc]

omit [MonoidalCategory C] in
/-- The components of `inclLeftChangeRight`. -/
theorem inclLeftChangeRight_hom_app (c : C) :
    (inclLeftChangeRight C F).hom.app c = (Prod.mkHom (𝟙 c) (η F)) := rfl

instance : NatTrans.IsMonoidal (inclLeftChangeRight C F).hom where
  unit := by
    refine Prod.hom_ext ?_ ?_ <;>
      simp [inclLeftChangeRight_hom_app, Functor.LaxMonoidal.comp_ε, Canon.constUnit_ε]
    · exact Category.comp_id _
    · exact (congrArg (· ≫ η F)
        ((congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _))).trans
        (Functor.Monoidal.ε_η F)
  tensor x y := by
    refine Prod.hom_ext ?_ ?_ <;>
      simp [inclLeftChangeRight_hom_app, Functor.LaxMonoidal.comp_μ, Canon.constUnit_μ]
    · exact (Category.comp_id _).trans (id_tensorHom_id _ _).symm
    · exact μ_map_leftUnitor_η F

omit [MonoidalCategory D] [MonoidalCategory E] [F.Monoidal] in
/-- The components of `inclRightChangeRight`. -/
theorem inclRightChangeRight_hom_app (d : D) :
    (inclRightChangeRight C F).hom.app d = 𝟙 _ := rfl

instance : NatTrans.IsMonoidal (inclRightChangeRight C F).hom where
  unit := by
    refine Prod.hom_ext ?_ ?_ <;>
      simp [inclRightChangeRight_hom_app, Functor.LaxMonoidal.comp_ε, Canon.constUnit_ε]
    · exact rfl
    · exact Category.comp_id _
  tensor x y := by
    refine Prod.hom_ext ?_ ?_ <;>
      simp [inclRightChangeRight_hom_app, Functor.LaxMonoidal.comp_μ, Canon.constUnit_μ,
        Canon.constUnit_map]
    · exact (Category.comp_id _).trans ((congrArg (· ≫ ((λ_ (𝟙_ C)).hom ≫ 𝟙 _))
        (id_tensorHom_id _ _)).trans ((Category.id_comp _).trans (Category.comp_id _))).symm
    · exact (Category.comp_id _).trans ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
        (Category.id_comp _)).symm

omit [MonoidalCategory D] [MonoidalCategory E] [F.Monoidal] in
/-- The components of `inclLeftChangeLeft`. -/
theorem inclLeftChangeLeft_hom_app (d : D) :
    (inclLeftChangeLeft C F).hom.app d = 𝟙 _ := rfl

instance : NatTrans.IsMonoidal (inclLeftChangeLeft C F).hom where
  unit := by
    refine Prod.hom_ext ?_ ?_ <;>
      simp [inclLeftChangeLeft_hom_app, Functor.LaxMonoidal.comp_ε, Canon.constUnit_ε]
    · exact Category.comp_id _
    · exact rfl
  tensor x y := by
    refine Prod.hom_ext ?_ ?_ <;>
      simp [inclLeftChangeLeft_hom_app, Functor.LaxMonoidal.comp_μ, Canon.constUnit_μ,
        Canon.constUnit_map]
    · exact (Category.comp_id _).trans ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
        (Category.id_comp _)).symm
    · exact (Category.comp_id _).trans ((congrArg (· ≫ ((λ_ (𝟙_ C)).hom ≫ 𝟙 _))
        (id_tensorHom_id _ _)).trans ((Category.id_comp _).trans (Category.comp_id _))).symm

omit [MonoidalCategory C] in
/-- The components of `inclRightChangeLeft`. -/
theorem inclRightChangeLeft_hom_app (c : C) :
    (inclRightChangeLeft C F).hom.app c = (Prod.mkHom (η F) (𝟙 c)) := rfl

instance : NatTrans.IsMonoidal (inclRightChangeLeft C F).hom where
  unit := by
    refine Prod.hom_ext ?_ ?_ <;>
      simp [inclRightChangeLeft_hom_app, Functor.LaxMonoidal.comp_ε, Canon.constUnit_ε]
    · exact (congrArg (· ≫ η F)
        ((congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _))).trans
        (Functor.Monoidal.ε_η F)
    · exact Category.comp_id _
  tensor x y := by
    refine Prod.hom_ext ?_ ?_ <;>
      simp [inclRightChangeLeft_hom_app, Functor.LaxMonoidal.comp_μ, Canon.constUnit_μ]
    · exact μ_map_leftUnitor_η F
    · exact (Category.comp_id _).trans (id_tensorHom_id _ _).symm

end Inclusions

section Right

variable {k : Type u} [Field k] {A B E W : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {C : Canon.CentralAlgebra A B} {T : Canon.CentralAlgebra B E} {T' : Canon.CentralAlgebra A E}
  (γ : Canon.CentralAlgebraComposition C T T')
  {H : W.carrier ⥤ B.carrier} [H.Braided] (hH : Canon.IsCocontinuousLinear k H)
  {D : Canon.CentralAlgebra W E} (F : D.carrier ⥤ T.carrier) [F.Monoidal]

/-- The projection with the second factor changed. -/
noncomputable abbrev changeRightProj : C.carrier × D.carrier ⥤ T'.carrier :=
  (𝟭 C.carrier).prod F ⋙ γ.proj

omit [F.Monoidal] in
/-- The projection with the second factor changed is cocontinuous in each variable. -/
theorem isCocontinuousBilinear_changeRightProj (hF : Canon.IsCocontinuousLinear k F) :
    Canon.IsCocontinuousBilinear k (Functor.curry.obj (changeRightProj γ F)) where
  cocontinuousLinear_left c := (hF.comp (γ.cocontinuousBilinear.cocontinuousLinear_left c)).of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) fun g => by simp)
  cocontinuousLinear_right d :=
    (γ.cocontinuousBilinear.cocontinuousLinear_right (F.obj d)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun g => by simp)

variable (σ : H ⋙ T.leftFunctor ≅ D.leftFunctor ⋙ F) [NatTrans.IsMonoidal σ.hom]

/-- The middle isomorphism with the second factor changed. -/
noncomputable def changeRightMiddle :
    ((H ⋙ C.central.right) ⋙ Canon.DrinfeldCenter.forget C.carrier) ⋙
        Canon.inclLeft C.carrier D.carrier ⋙ changeRightProj γ F ≅
      D.leftFunctor ⋙ Canon.inclRight C.carrier D.carrier ⋙ changeRightProj γ F :=
  Functor.isoWhiskerLeft ((H ⋙ C.central.right) ⋙ Canon.DrinfeldCenter.forget C.carrier)
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (inclLeftChangeRight C.carrier F) γ.proj) ≪≫
    Functor.isoWhiskerRight
      (Functor.associator H C.central.right (Canon.DrinfeldCenter.forget C.carrier)) _ ≪≫
    (Functor.associator H C.rightFunctor _) ≪≫ Functor.isoWhiskerLeft H γ.middle ≪≫
    (Functor.associator H T.leftFunctor _).symm ≪≫
    Functor.isoWhiskerRight σ (Canon.inclRight C.carrier T.carrier ⋙ γ.proj) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (inclRightChangeRight C.carrier F).symm γ.proj ≪≫
        Functor.associator _ _ _)

omit [H.Braided] [NatTrans.IsMonoidal σ.hom] in
/-- The middle isomorphism with the second factor changed, at an object. -/
theorem changeRightMiddle_hom_app (w : W.carrier) :
    (changeRightMiddle γ F σ).hom.app w =
      γ.proj.map (Prod.mkHom (𝟙 _) (η F)) ≫ γ.middle.hom.app (H.obj w) ≫
        γ.proj.map (Prod.mkHom (𝟙 _) (σ.hom.app w)) := by
  simp [changeRightMiddle, inclLeftChangeRight_hom_app]
  congr 2
  exact (congrArg (_ ≫ ·) (γ.proj.map_id _)).trans (Category.comp_id _)

instance : NatTrans.IsMonoidal (changeRightMiddle γ F σ).hom := by
  have := γ.middle_isMonoidal
  unfold changeRightMiddle
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  -- The instance of a long composite of monoidal natural transformations is large.
  set_option synthInstance.maxSize 1000 in
  infer_instance

variable {σ} (hσ : ∀ w, CrossesAlong F (T.central.left.obj (H.obj w)) (D.central.left.obj w)
  (σ.hom.app w))

omit [NatTrans.IsMonoidal σ.hom] in
include hσ in
/-- The changed middle isomorphism crosses pairs by the half-braidings. -/
theorem changeRightMiddle_crossing (w : W.carrier) (p : C.carrier × D.carrier) :
    Canon.pairCrossing (changeRightProj γ F)
          ((Objects.restrictTarget C H hH).central.right.obj w) (𝟙_ _) p ≫
        (changeRightProj γ F).obj p ◁ (changeRightMiddle γ F σ).hom.app w =
      (changeRightMiddle γ F σ).hom.app w ▷ (changeRightProj γ F).obj p ≫
        Canon.pairCrossing (changeRightProj γ F) (𝟙_ _) (D.central.left.obj w) p := by
  rw [changeRightMiddle_hom_app]
  refine crossing_comp ?_ (crossing_comp (γ.middle_crossing (H.obj w) (p.1, F.obj p.2))
    (pairCrossing_changeRight F γ.proj (𝟙_ _) (hσ w) p))
  exact crossing_inv (pairCrossing_changeRight F γ.proj (C.central.right.obj (H.obj w))
    (crossesAlong_ε F) p)
    (((γ.proj.map_comp _ _).symm.trans (congrArg γ.proj.map
      (Prod.hom_ext (Category.comp_id _) (Functor.Monoidal.ε_η F)))).trans (γ.proj.map_id _))
    (((γ.proj.map_comp _ _).symm.trans (congrArg γ.proj.map
      (Prod.hom_ext (Category.comp_id _) (Functor.Monoidal.η_ε F)))).trans (γ.proj.map_id _))

/-- The comparison for `A` with the second factor changed. -/
noncomputable def changeRightLeftIso :
    T'.leftFunctor ≅ C.leftFunctor ⋙ Canon.inclLeft C.carrier D.carrier ⋙ changeRightProj γ F :=
  γ.leftIso ≪≫ Functor.isoWhiskerLeft C.leftFunctor
    (Functor.isoWhiskerRight (inclLeftChangeRight C.carrier F).symm γ.proj ≪≫
      Functor.associator _ _ _)

/-- The comparison for `A` with the second factor changed, at an object. -/
theorem changeRightLeftIso_hom_app (a : A.carrier) :
    (changeRightLeftIso γ F).hom.app a =
      γ.leftIso.hom.app a ≫ γ.proj.map (Prod.mkHom (𝟙 _) (ε F)) := by
  simp [changeRightLeftIso]
  rfl

instance : NatTrans.IsMonoidal (changeRightLeftIso γ F).hom := by
  have := γ.leftIso_isMonoidal
  unfold changeRightLeftIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

/-- The changed comparison for `A` crosses pairs by the half-braidings. -/
theorem changeRightLeftIso_crossing (a : A.carrier) (p : C.carrier × D.carrier) :
    ((T'.central.left.obj a).2.β ((changeRightProj γ F).obj p)).hom ≫
        (changeRightProj γ F).obj p ◁ (changeRightLeftIso γ F).hom.app a =
      (changeRightLeftIso γ F).hom.app a ▷ (changeRightProj γ F).obj p ≫
        Canon.pairCrossing (changeRightProj γ F) (C.central.left.obj a) (𝟙_ _) p := by
  rw [changeRightLeftIso_hom_app]
  exact crossing_comp (γ.leftIso_crossing a (p.1, F.obj p.2))
    (pairCrossing_changeRight F γ.proj (C.central.left.obj a) (crossesAlong_ε F) p)

variable (ρ : T.rightFunctor ≅ D.rightFunctor ⋙ F) [NatTrans.IsMonoidal ρ.hom]

/-- The comparison for `E` with the second factor changed. -/
noncomputable def changeRightRightIso :
    T'.rightFunctor ≅ D.rightFunctor ⋙ Canon.inclRight C.carrier D.carrier ⋙ changeRightProj γ F :=
  γ.rightIso ≪≫ Functor.isoWhiskerRight ρ (Canon.inclRight C.carrier T.carrier ⋙ γ.proj) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (inclRightChangeRight C.carrier F).symm γ.proj ≪≫
        Functor.associator _ _ _)

omit [F.Monoidal] [NatTrans.IsMonoidal ρ.hom] in
/-- The comparison for `E` with the second factor changed, at an object. -/
theorem changeRightRightIso_hom_app (e : E.carrier) :
    (changeRightRightIso γ F ρ).hom.app e =
      γ.rightIso.hom.app e ≫ γ.proj.map (Prod.mkHom (𝟙 _) (ρ.hom.app e)) := by
  simp [changeRightRightIso]
  congr 1
  exact (congrArg (_ ≫ ·) (γ.proj.map_id _)).trans (Category.comp_id _)

instance : NatTrans.IsMonoidal (changeRightRightIso γ F ρ).hom := by
  have := γ.rightIso_isMonoidal
  unfold changeRightRightIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

variable {ρ} (hρ : ∀ e, CrossesAlong F (T.central.right.obj e) (D.central.right.obj e)
  (ρ.hom.app e))

omit [NatTrans.IsMonoidal ρ.hom] in
include hρ in
/-- The changed comparison for `E` crosses pairs by the half-braidings. -/
theorem changeRightRightIso_crossing (e : E.carrier) (p : C.carrier × D.carrier) :
    ((T'.central.right.obj e).2.β ((changeRightProj γ F).obj p)).hom ≫
        (changeRightProj γ F).obj p ◁ (changeRightRightIso γ F ρ).hom.app e =
      (changeRightRightIso γ F ρ).hom.app e ▷ (changeRightProj γ F).obj p ≫
        Canon.pairCrossing (changeRightProj γ F) (𝟙_ _) (D.central.right.obj e) p := by
  rw [changeRightRightIso_hom_app]
  exact crossing_comp (γ.rightIso_crossing e (p.1, F.obj p.2))
    (pairCrossing_changeRight F γ.proj (𝟙_ _) (hρ e) p)

/-- The composition with the second factor changed, from its universality. -/
noncomputable def changeRightComposition (hF : Canon.IsCocontinuousLinear k F)
    (universal :
      letI := Canon.restrictRightAction (Objects.restrictTarget C H hH).rightFunctor C.carrier
      letI := Canon.restrictLeftAction D.leftFunctor D.carrier
      (Canon.middleBalancedFunctor (changeRightMiddle γ F σ)
        (fun c => ((isCocontinuousBilinear_changeRightProj γ F hF).cocontinuousLinear_left
          c).isRightExactLinear)
        (fun d => ((isCocontinuousBilinear_changeRightProj γ F hF).cocontinuousLinear_right
          d).isRightExactLinear)).IsBalancedDeligneKellyProduct) :
    Canon.CentralAlgebraComposition (Objects.restrictTarget C H hH) D T' where
  proj := changeRightProj γ F
  cocontinuousBilinear := isCocontinuousBilinear_changeRightProj γ F hF
  middle := changeRightMiddle γ F σ
  middle_isMonoidal := inferInstanceAs (NatTrans.IsMonoidal (changeRightMiddle γ F σ).hom)
  middle_crossing := changeRightMiddle_crossing γ hH F hσ
  leftIso := changeRightLeftIso γ F
  leftIso_isMonoidal := inferInstance
  leftIso_crossing := changeRightLeftIso_crossing γ F
  rightIso := changeRightRightIso γ F ρ
  rightIso_isMonoidal := inferInstance
  rightIso_crossing := changeRightRightIso_crossing γ F hρ
  universal := universal

end Right

section Left

variable {k : Type u} [Field k] {A B E W : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {C : Canon.CentralAlgebra A B} {T : Canon.CentralAlgebra B E} {T' : Canon.CentralAlgebra A E}
  (γ : Canon.CentralAlgebraComposition C T T')
  {H : W.carrier ⥤ B.carrier} [H.Braided] (hH : Canon.IsCocontinuousLinear k H)
  {D : Canon.CentralAlgebra A W} (F : D.carrier ⥤ C.carrier) [F.Monoidal]

/-- The projection with the first factor changed. -/
noncomputable abbrev changeLeftProj : D.carrier × T.carrier ⥤ T'.carrier :=
  F.prod (𝟭 T.carrier) ⋙ γ.proj

omit [F.Monoidal] in
/-- The projection with the first factor changed is cocontinuous in each variable. -/
theorem isCocontinuousBilinear_changeLeftProj (hF : Canon.IsCocontinuousLinear k F) :
    Canon.IsCocontinuousBilinear k (Functor.curry.obj (changeLeftProj γ F)) where
  cocontinuousLinear_left d :=
    (γ.cocontinuousBilinear.cocontinuousLinear_left (F.obj d)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun g => by simp)
  cocontinuousLinear_right c := (hF.comp (γ.cocontinuousBilinear.cocontinuousLinear_right c)).of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) fun g => by simp)

variable (σ : H ⋙ C.rightFunctor ≅ D.rightFunctor ⋙ F) [NatTrans.IsMonoidal σ.hom]

/-- The middle isomorphism with the first factor changed. -/
noncomputable def changeLeftMiddle :
    D.rightFunctor ⋙ Canon.inclLeft D.carrier T.carrier ⋙ changeLeftProj γ F ≅
      ((H ⋙ T.central.left) ⋙ Canon.DrinfeldCenter.forget T.carrier) ⋙
        Canon.inclRight D.carrier T.carrier ⋙ changeLeftProj γ F :=
  Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (inclLeftChangeLeft T.carrier F) γ.proj ≪≫
        Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight σ.symm (Canon.inclLeft C.carrier T.carrier ⋙ γ.proj) ≪≫
    Functor.associator H C.rightFunctor _ ≪≫ Functor.isoWhiskerLeft H γ.middle ≪≫
    (Functor.associator H T.leftFunctor _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.associator H T.central.left (Canon.DrinfeldCenter.forget T.carrier)).symm _ ≪≫
    Functor.isoWhiskerLeft ((H ⋙ T.central.left) ⋙ Canon.DrinfeldCenter.forget T.carrier)
      (Functor.isoWhiskerRight (inclRightChangeLeft T.carrier F).symm γ.proj ≪≫
        Functor.associator _ _ _)

omit [H.Braided] [NatTrans.IsMonoidal σ.hom] in
/-- The middle isomorphism with the first factor changed, at an object. -/
theorem changeLeftMiddle_hom_app (w : W.carrier) :
    (changeLeftMiddle γ F σ).hom.app w =
      γ.proj.map (Prod.mkHom (σ.inv.app w) (𝟙 _)) ≫ γ.middle.hom.app (H.obj w) ≫
        γ.proj.map (Prod.mkHom (ε F) (𝟙 _)) := by
  simp [changeLeftMiddle]
  exact (congrArg (· ≫ _) (γ.proj.map_id _)).trans (Category.id_comp _)

instance : NatTrans.IsMonoidal (changeLeftMiddle γ F σ).hom := by
  have := γ.middle_isMonoidal
  unfold changeLeftMiddle
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  -- The instance of a long composite of monoidal natural transformations is large.
  set_option synthInstance.maxSize 2000 in
  infer_instance

variable {σ} (hσ : ∀ w, CrossesAlong F (C.central.right.obj (H.obj w)) (D.central.right.obj w)
  (σ.hom.app w))

omit [NatTrans.IsMonoidal σ.hom] in
include hσ in
/-- The changed middle isomorphism crosses pairs by the half-braidings. -/
theorem changeLeftMiddle_crossing (w : W.carrier) (p : D.carrier × T.carrier) :
    Canon.pairCrossing (changeLeftProj γ F) (D.central.right.obj w) (𝟙_ _) p ≫
        (changeLeftProj γ F).obj p ◁ (changeLeftMiddle γ F σ).hom.app w =
      (changeLeftMiddle γ F σ).hom.app w ▷ (changeLeftProj γ F).obj p ≫
        Canon.pairCrossing (changeLeftProj γ F) (𝟙_ _)
          ((Objects.restrictSource T H hH).central.left.obj w) p := by
  rw [changeLeftMiddle_hom_app]
  refine crossing_comp ?_ (crossing_comp (γ.middle_crossing (H.obj w) (F.obj p.1, p.2))
    (pairCrossing_changeLeft F γ.proj (T.central.left.obj (H.obj w)) (crossesAlong_ε F) p))
  exact crossing_inv (pairCrossing_changeLeft F γ.proj (𝟙_ _) (hσ w) p)
    (((γ.proj.map_comp _ _).symm.trans (congrArg γ.proj.map
      (Prod.hom_ext (σ.hom_inv_id_app w) (Category.comp_id _)))).trans (γ.proj.map_id _))
    (((γ.proj.map_comp _ _).symm.trans (congrArg γ.proj.map
      (Prod.hom_ext (σ.inv_hom_id_app w) (Category.comp_id _)))).trans (γ.proj.map_id _))

/-- The comparison for `E` with the first factor changed. -/
noncomputable def changeLeftRightIso :
    T'.rightFunctor ≅ T.rightFunctor ⋙ Canon.inclRight D.carrier T.carrier ⋙ changeLeftProj γ F :=
  γ.rightIso ≪≫ Functor.isoWhiskerLeft T.rightFunctor
    (Functor.isoWhiskerRight (inclRightChangeLeft T.carrier F).symm γ.proj ≪≫
      Functor.associator _ _ _)

/-- The comparison for `E` with the first factor changed, at an object. -/
theorem changeLeftRightIso_hom_app (e : E.carrier) :
    (changeLeftRightIso γ F).hom.app e =
      γ.rightIso.hom.app e ≫ γ.proj.map (Prod.mkHom (ε F) (𝟙 _)) := by
  simp [changeLeftRightIso]
  rfl

instance : NatTrans.IsMonoidal (changeLeftRightIso γ F).hom := by
  have := γ.rightIso_isMonoidal
  unfold changeLeftRightIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

/-- The changed comparison for `E` crosses pairs by the half-braidings. -/
theorem changeLeftRightIso_crossing (e : E.carrier) (p : D.carrier × T.carrier) :
    ((T'.central.right.obj e).2.β ((changeLeftProj γ F).obj p)).hom ≫
        (changeLeftProj γ F).obj p ◁ (changeLeftRightIso γ F).hom.app e =
      (changeLeftRightIso γ F).hom.app e ▷ (changeLeftProj γ F).obj p ≫
        Canon.pairCrossing (changeLeftProj γ F) (𝟙_ _) (T.central.right.obj e) p := by
  rw [changeLeftRightIso_hom_app]
  exact crossing_comp (γ.rightIso_crossing e (F.obj p.1, p.2))
    (pairCrossing_changeLeft F γ.proj (T.central.right.obj e) (crossesAlong_ε F) p)

variable (ρ : C.leftFunctor ≅ D.leftFunctor ⋙ F) [NatTrans.IsMonoidal ρ.hom]

/-- The comparison for `A` with the first factor changed. -/
noncomputable def changeLeftLeftIso :
    T'.leftFunctor ≅ D.leftFunctor ⋙ Canon.inclLeft D.carrier T.carrier ⋙ changeLeftProj γ F :=
  γ.leftIso ≪≫ Functor.isoWhiskerRight ρ (Canon.inclLeft C.carrier T.carrier ⋙ γ.proj) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (inclLeftChangeLeft T.carrier F).symm γ.proj ≪≫
        Functor.associator _ _ _)

omit [F.Monoidal] [NatTrans.IsMonoidal ρ.hom] in
/-- The comparison for `A` with the first factor changed, at an object. -/
theorem changeLeftLeftIso_hom_app (a : A.carrier) :
    (changeLeftLeftIso γ F ρ).hom.app a =
      γ.leftIso.hom.app a ≫ γ.proj.map (Prod.mkHom (ρ.hom.app a) (𝟙 _)) := by
  simp [changeLeftLeftIso]
  congr 1
  exact (congrArg (_ ≫ ·) (γ.proj.map_id _)).trans (Category.comp_id _)

instance : NatTrans.IsMonoidal (changeLeftLeftIso γ F ρ).hom := by
  have := γ.leftIso_isMonoidal
  unfold changeLeftLeftIso
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom]
  infer_instance

variable {ρ} (hρ : ∀ a, CrossesAlong F (C.central.left.obj a) (D.central.left.obj a)
  (ρ.hom.app a))

omit [NatTrans.IsMonoidal ρ.hom] in
include hρ in
/-- The changed comparison for `A` crosses pairs by the half-braidings. -/
theorem changeLeftLeftIso_crossing (a : A.carrier) (p : D.carrier × T.carrier) :
    ((T'.central.left.obj a).2.β ((changeLeftProj γ F).obj p)).hom ≫
        (changeLeftProj γ F).obj p ◁ (changeLeftLeftIso γ F ρ).hom.app a =
      (changeLeftLeftIso γ F ρ).hom.app a ▷ (changeLeftProj γ F).obj p ≫
        Canon.pairCrossing (changeLeftProj γ F) (D.central.left.obj a) (𝟙_ _) p := by
  rw [changeLeftLeftIso_hom_app]
  exact crossing_comp (γ.leftIso_crossing a (F.obj p.1, p.2))
    (pairCrossing_changeLeft F γ.proj (𝟙_ _) (hρ a) p)

/-- The composition with the first factor changed, from its universality. -/
noncomputable def changeLeftComposition (hF : Canon.IsCocontinuousLinear k F)
    (universal :
      letI := Canon.restrictRightAction D.rightFunctor D.carrier
      letI := Canon.restrictLeftAction (Objects.restrictSource T H hH).leftFunctor T.carrier
      (Canon.middleBalancedFunctor (changeLeftMiddle γ F σ)
        (fun d => ((isCocontinuousBilinear_changeLeftProj γ F hF).cocontinuousLinear_left
          d).isRightExactLinear)
        (fun c => ((isCocontinuousBilinear_changeLeftProj γ F hF).cocontinuousLinear_right
          c).isRightExactLinear)).IsBalancedDeligneKellyProduct) :
    Canon.CentralAlgebraComposition D (Objects.restrictSource T H hH) T' where
  proj := changeLeftProj γ F
  cocontinuousBilinear := isCocontinuousBilinear_changeLeftProj γ F hF
  middle := changeLeftMiddle γ F σ
  middle_isMonoidal := inferInstanceAs (NatTrans.IsMonoidal (changeLeftMiddle γ F σ).hom)
  middle_crossing := changeLeftMiddle_crossing γ hH F hσ
  leftIso := changeLeftLeftIso γ F ρ
  leftIso_isMonoidal := inferInstance
  leftIso_crossing := changeLeftLeftIso_crossing γ F hρ
  rightIso := changeLeftRightIso γ F
  rightIso_isMonoidal := inferInstance
  rightIso_crossing := changeLeftRightIso_crossing γ F
  universal := universal

end Left

end BraidedDualizability.BrTensModel.Duals
