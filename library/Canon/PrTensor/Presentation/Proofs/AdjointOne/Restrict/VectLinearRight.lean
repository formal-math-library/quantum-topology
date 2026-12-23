/-
Functors of bimodule categories commute with vector spaces acting on the right.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionVect

/-!
# Linearity over vector spaces on the right

* `BraidedDualizability.AdjointOne.exists_rightLinearOver_vect`: a cocontinuous linear functor
  commutes with right actions of vector spaces.
* `BraidedDualizability.AdjointOne.isBilinearOver_vect_right`: such a structure is compatible
  with every linearity on the left.
* `BraidedDualizability.AdjointOne.exists_bimodHom_of_leftLinear`: so a left linear functor is
  the functor of a bimodule functor.
-/

open CategoryTheory MonoidalCategory PrTensor TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.OplaxLeftLinear

namespace BraidedDualizability.AdjointOne

universe u

variable {k : Type u} [Field k] {E₁ E₂ : TensCat k}
  {M : BimodCatB E₁ (BrTensCat.vect k).toTensCat} {Q : BimodCatB E₂ (BrTensCat.vect k).toTensCat}
  {F : M.carrier ⥤ Q.carrier}

section Identities

variable {C : Type*} [Category C] [MonoidalCategory C] {W : Type*} [Category W]
  [MonoidalRightAction C W]

/-- The associator of a right action after a whiskered morphism. -/
theorem actionHomRight_whiskerRight_comp_assocIso (w : W) {x y : C} (t : x ⟶ y) (z : C) :
    w ⊴ᵣ (t ▷ z) ≫ (αᵣ w y z).hom = (αᵣ w x z).hom ≫ (w ⊴ᵣ t) ⊵ᵣ z := by
  simp [MonoidalRightAction.actionHomRight_whiskerRight]

/-- The associator of a right action at the unit. -/
theorem actionAssocIso_unit_left (w : W) (z : C) :
    (αᵣ w (𝟙_ C) z).hom = w ⊴ᵣ (λ_ z).hom ≫ (ρᵣ w).inv ⊵ᵣ z := by
  simp [MonoidalRightAction.actionHom_leftUnitor, ← MonoidalRightAction.comp_actionHomLeft]

end Identities

/-- A cocontinuous linear functor commutes with the right actions of vector spaces. -/
theorem exists_rightLinearOver_vect (hF : IsCocontinuousLinear k F) :
    Nonempty (RightLinearOver (𝟭 (BrTensCat.vect k).toTensCat.carrier) F) := by
  have h₁ (m : M.carrier) := isCocontinuousLinear_iff.1 ((M.rightAction_bilinear.2 m).comp k hF)
  have h₂ (m : M.carrier) := isCocontinuousLinear_iff.1 (Q.rightAction_bilinear.2 (F.obj m))
  have htr (V' : (BrTensCat.vect k).toTensCat.carrier) (m : M.carrier) := isCocontinuousLinear_iff.1
    (((BrTensCat.vect k).toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 V').comp k
      ((M.rightAction_bilinear.2 m).comp k hF))
  let e (m : M.carrier) : F.obj (m ⊙ᵣ 𝟙_ (BrTensCat.vect k).toTensCat.carrier) ≅
      F.obj m ⊙ᵣ 𝟙_ (BrTensCat.vect k).toTensCat.carrier :=
    F.mapIso (ρᵣ m) ≪≫ (ρᵣ (F.obj m)).symm
  let a (m : M.carrier) (V : (BrTensCat.vect k).toTensCat.carrier) : F.obj (m ⊙ᵣ V) ≅
      F.obj m ⊙ᵣ V :=
    (Canon.CocontinuousModule.extendIso (h₁ m) (h₂ m) (e m)).app V
  have a₁ (m : M.carrier) :
      (a m (𝟙_ (BrTensCat.vect k).toTensCat.carrier)).hom =
        F.map (ρᵣ m).hom ≫ (ρᵣ (F.obj m)).inv :=
    Canon.CocontinuousModule.extend_app_line (h₁ m) (h₂ m) (e m).hom
  have nr {V V' : (BrTensCat.vect k).toTensCat.carrier} (f : V ⟶ V') (m : M.carrier) :
      F.map (m ⊴ᵣ f) ≫ (a m V').hom = (a m V).hom ≫ F.obj m ⊴ᵣ f :=
    (Canon.CocontinuousModule.extendIso (h₁ m) (h₂ m) (e m)).hom.naturality f
  have nl {m m' : M.carrier} (g : m ⟶ m') (V : (BrTensCat.vect k).toTensCat.carrier) :
      F.map (g ⊵ᵣ V) ≫ (a m' V).hom = (a m V).hom ≫ F.map g ⊵ᵣ V := by
    refine Canon.CocontinuousModule.hom_ext_of_points (h₁ m) (V := V) fun
      (t : 𝟙_ (BrTensCat.vect k).toTensCat.carrier ⟶ V) => ?_
    change F.map (m ⊴ᵣ t) ≫ F.map (g ⊵ᵣ V) ≫ (a m' V).hom =
      F.map (m ⊴ᵣ t) ≫ (a m V).hom ≫ F.map g ⊵ᵣ V
    rw [← F.map_comp_assoc, MonoidalRightAction.action_exchange, F.map_comp_assoc, nr,
      reassoc_of% (nr t m), MonoidalRightAction.action_exchange,
      ← Category.assoc (F.map _) (a m' _).hom, ← Category.assoc (a m _).hom]
    congr 1
    rw [a₁, a₁, ← F.map_comp_assoc, ← MonoidalRightAction.actionUnitIso_hom_naturality,
      F.map_comp_assoc, Category.assoc]
    simp
  refine ⟨{ iso := a, naturality_left := nl,
            naturality_right := fun m _ _ f => nr f m,
            associativity := fun m V V' => ?_, unitality := fun m => ?_ }⟩
  · change (a m (V ⊗ V')).hom ≫ F.obj m ⊴ᵣ 𝟙 (V ⊗ V') ≫ (αᵣ (F.obj m) V V').hom =
      F.map (αᵣ m V V').hom ≫ (a (m ⊙ᵣ V) V').hom ≫ (a m V).hom ⊵ᵣ V'
    rw [MonoidalRightAction.actionHomRight_id, Category.id_comp]
    refine Canon.CocontinuousModule.hom_ext_of_points (htr V' m) (V := V)
      fun (t : 𝟙_ (BrTensCat.vect k).toTensCat.carrier ⟶ V) => ?_
    change F.map (m ⊴ᵣ (t ▷ V')) ≫ (a m (V ⊗ V')).hom ≫ (αᵣ (F.obj m) V V').hom =
      F.map (m ⊴ᵣ (t ▷ V')) ≫ F.map (αᵣ m V V').hom ≫ (a (m ⊙ᵣ V) V').hom ≫
        (a m V).hom ⊵ᵣ V'
    rw [reassoc_of% (nr (t ▷ V') m), actionHomRight_whiskerRight_comp_assocIso,
      ← F.map_comp_assoc, actionHomRight_whiskerRight_comp_assocIso, F.map_comp_assoc,
      reassoc_of% (nl (m ⊴ᵣ t) V'), ← MonoidalRightAction.comp_actionHomLeft, nr t m,
      MonoidalRightAction.comp_actionHomLeft]
    simp only [← Category.assoc]
    congr 1
    rw [actionAssocIso_unit_left, actionAssocIso_unit_left, a₁, ← Category.assoc,
      ← nr (λ_ V').hom m, F.map_comp]
    simp only [Category.assoc]
    congr 1
    rw [reassoc_of% (nl (ρᵣ m).inv V'), ← MonoidalRightAction.comp_actionHomLeft,
      Iso.map_inv_hom_id_assoc]
  · change (a m (𝟙_ (BrTensCat.vect k).toTensCat.carrier)).hom ≫
      F.obj m ⊴ᵣ 𝟙 (𝟙_ (BrTensCat.vect k).toTensCat.carrier) ≫ (ρᵣ (F.obj m)).hom =
        F.map (ρᵣ m).hom
    rw [MonoidalRightAction.actionHomRight_id, Category.id_comp, a₁, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

/-- Linearity over vector spaces on the right is compatible with every linearity on the left. -/
theorem isBilinearOver_vect_right {G : E₁.carrier ⥤ E₂.carrier} [G.Monoidal]
    (hF : IsCocontinuousLinear k F) (l : LeftLinearOver G F)
    (r : RightLinearOver (𝟭 (BrTensCat.vect k).toTensCat.carrier) F) :
    IsBilinearOver l r := by
  intro a z V
  have h : Canon.IsCocontinuousLinear k
      ((MonoidalRightAction.curriedAction (BrTensCat.vect k).toTensCat.carrier M.carrier).flip.obj
        (a ⊙ₗ z) ⋙ F) :=
    isCocontinuousLinear_iff.1 ((M.rightAction_bilinear.2 (a ⊙ₗ z)).comp k hF)
  refine Canon.CocontinuousModule.hom_ext_of_points h (V := V) fun
      (t : 𝟙_ (BrTensCat.vect k).toTensCat.carrier ⟶ V) => ?_
  change F.map ((a ⊙ₗ z) ⊴ᵣ t) ≫ F.map (BimoduleCategory.middleAssocIso a z V).hom ≫
      (l.iso a (z ⊙ᵣ V)).hom ≫ G.obj a ⊴ₗ (r.iso z V).hom =
    F.map ((a ⊙ₗ z) ⊴ᵣ t) ≫ (r.iso (a ⊙ₗ z) V).hom ≫ (l.iso a z).hom ⊵ᵣ V ≫
      (BimoduleCategory.middleAssocIso (G.obj a) (F.obj z) V).hom
  have n₁ := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 z) t
  simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHomLeft,
    MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id] at n₁
  have n₂ := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 (G.obj a)) (𝟙 (F.obj z)) t
  simp only [MonoidalLeftAction.id_actionHom, MonoidalLeftAction.id_actionHomLeft,
    MonoidalRightAction.id_actionHom, MonoidalLeftAction.actionHom_id] at n₂
  have u₁ (m : M.carrier) : (r.iso m (𝟙_ (BrTensCat.vect k).toTensCat.carrier)).hom =
      F.map (ρᵣ m).hom ≫ (ρᵣ (F.obj m)).inv := by
    have h := r.unitality m
    rw [← h]
    simp
  have t₂ : (ρᵣ (G.obj a ⊙ₗ F.obj z)).inv ≫
      (BimoduleCategory.middleAssocIso (G.obj a) (F.obj z) (𝟙_ _)).hom =
        G.obj a ⊴ₗ (ρᵣ[(BrTensCat.vect k).toTensCat.carrier] (F.obj z)).inv := by
    rw [← cancel_mono (G.obj a ⊴ₗ (ρᵣ[(BrTensCat.vect k).toTensCat.carrier] (F.obj z)).hom),
      Category.assoc, BimoduleCategory.triangle_right,
      MonoidalLeftAction.actionHomRight_inv_hom, Iso.inv_hom_id]
  have rl := fun (m : M.carrier) => (r.naturality_right m t)
  dsimp only [Functor.id_obj, Functor.id_map] at rl ⊢
  rw [← F.map_comp_assoc, n₁, F.map_comp_assoc,
    reassoc_of% (show F.map (a ⊴ₗ (z ⊴ᵣ t)) ≫ (l.iso a (z ⊙ᵣ V)).hom =
      (l.iso a _).hom ≫ G.obj a ⊴ₗ F.map (z ⊴ᵣ t) from l.naturality_right a _),
    ← MonoidalLeftAction.actionHomRight_comp, rl, reassoc_of% (rl (a ⊙ₗ z)),
    MonoidalRightAction.action_exchange_assoc, n₂, MonoidalLeftAction.actionHomRight_comp]
  simp only [← Category.assoc]
  congr 1
  rw [u₁, u₁, MonoidalLeftAction.actionHomRight_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% (l.naturality_right a (ρᵣ z).hom), ← F.map_comp_assoc,
    BimoduleCategory.triangle_right,
    reassoc_of% (MonoidalRightAction.actionUnitIso_inv_naturality
      (C := (BrTensCat.vect k).toTensCat.carrier) (l.iso a z).hom), t₂]

/-- A cocontinuous linear functor of left module categories with vector spaces acting on the right
is the functor of a bimodule functor. -/
theorem exists_bimodHom_of_leftLinear {D : TensCat k}
    {M N : BimodCatB D (BrTensCat.vect k).toTensCat} (Φ : M.carrier ⥤ N.carrier)
    [Φ.LeftLinear D.carrier] (hΦ : IsCocontinuousLinear k Φ) :
    ∃ G : M ⟶ N, G.toBimoduleFunctor.toFunctor = Φ := by
  let l : TensorCat.LeftLinearOver (𝟭 D.carrier) Φ :=
    { iso := fun d m => (Functor.LeftLinear.μₗIso Φ d m).symm
      naturality_left := fun g m => δₗ_naturality_left Φ g m
      naturality_right := fun d {m m'} f => δₗ_naturality_right Φ d f
      associativity := fun d d' m => by simp
      unitality := fun m => by simp }
  obtain ⟨r⟩ := exists_rightLinearOver_vect (M := M) (Q := N) (F := Φ) hΦ
  let G : M ⟶ N :=
    { toBimoduleFunctor :=
        { toFunctor := Φ
          leftLinear := inferInstance
          rightLinear := TensorCat.rightLinearOfLineator Φ (fun m c => r.iso m c)
            (fun m {c c'} f => r.naturality_right m f)
            (fun {m m'} g c => r.naturality_left g c)
            (fun m c c' => by simpa using r.associativity m c c')
            (fun m => by simpa using r.unitality m)
          isRightExactLinear := hΦ.isRightExactLinear k
          middle := isBilinearOver_vect_right (M := M) (Q := N) (F := Φ) hΦ l r }
      preservesColimits := hΦ.2.2 }
  exact ⟨G, rfl⟩

end BraidedDualizability.AdjointOne
