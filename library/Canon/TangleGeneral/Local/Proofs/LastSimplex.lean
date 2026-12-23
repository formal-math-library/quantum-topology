import Canon.TangleGeneral.Local.Proofs.Closure
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

/-!
# Products with a simplex in a new last direction

A diagram in `N` directions times the simplex `v` of a new last direction is left adjoint to
restriction to the indices with last place `v`.  The product keeps monomorphisms and levelwise
weak equivalences, and the restriction keeps targets, so the product keeps local monomorphisms.

## Main definitions

* `TangleGeneral.Local.snocFunctor v`: indices with `v` in a new last place.
* `TangleGeneral.Local.timesLast v`: the product with the simplex `v` in a new last direction.
* `TangleGeneral.Local.timesLastAdjunction v`: its right adjoint is restriction to last place `v`.

## Main results

* `TangleGeneral.Local.IsTarget.comp_snocFunctor`: restrictions of targets are targets.
* `TangleGeneral.Local.IsLocal.timesLast`: products of local monomorphisms are local.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat

noncomputable section

namespace TangleGeneral.Local

variable {N : ℕ} (v : SimplexCategory)

/-- The multi-indices with `v` in a new last place. -/
def snocFunctor : (Fin N → SimplexCategory) ⥤ (Fin (N + 1) → SimplexCategory) :=
  Functor.pi' (Fin.lastCases ((Functor.const _).obj v) fun j ↦
    Pi.eval (fun _ : Fin N ↦ SimplexCategory) j)

/-- The new place is constant. -/
theorem snocFunctor_comp_eval_last :
    snocFunctor (N := N) v ⋙ Pi.eval (fun _ : Fin (N + 1) ↦ SimplexCategory) (Fin.last N) =
      (Functor.const _).obj v := by
  simp [snocFunctor, Functor.pi'_eval]

/-- The other places are those of the multi-index. -/
theorem snocFunctor_comp_eval_castSucc (j : Fin N) :
    snocFunctor v ⋙ Pi.eval (fun _ : Fin (N + 1) ↦ SimplexCategory) j.castSucc =
      Pi.eval (fun _ : Fin N ↦ SimplexCategory) j := by
  simp [snocFunctor, Functor.pi'_eval]

/-- The new place. -/
theorem snocFunctor_obj_last (a : Fin N → SimplexCategory) :
    (snocFunctor v).obj a (Fin.last N) = v :=
  Functor.congr_obj (snocFunctor_comp_eval_last v) a

/-- The other places. -/
theorem snocFunctor_obj_castSucc (a : Fin N → SimplexCategory) (j : Fin N) :
    (snocFunctor v).obj a j.castSucc = a j :=
  Functor.congr_obj (snocFunctor_comp_eval_castSucc v j) a

variable {v}

/-- A map at the new place. -/
theorem snocFunctor_map_last {a b : Fin N → SimplexCategory} (g : a ⟶ b) :
    (snocFunctor v).map g (Fin.last N) =
      eqToHom ((snocFunctor_obj_last v a).trans (snocFunctor_obj_last v b).symm) := by
  refine (Functor.congr_hom (snocFunctor_comp_eval_last v) g).trans ?_
  erw [Category.id_comp, eqToHom_trans]
  rfl

/-- A map at the other places. -/
theorem snocFunctor_map_castSucc {a b : Fin N → SimplexCategory} (g : a ⟶ b) (j : Fin N) :
    (snocFunctor v).map g j.castSucc = eqToHom (snocFunctor_obj_castSucc v a j) ≫ g j ≫
      eqToHom (snocFunctor_obj_castSucc v b j).symm :=
  Functor.congr_hom (snocFunctor_comp_eval_castSucc v j) g

/-- A map to `v` at the last place makes a multi-index map to its beginning followed by `v`. -/
def snocMap (K : Fin (N + 1) → SimplexCategory) (f : K (Fin.last N) ⟶ v) :
    K ⟶ (snocFunctor v).obj ((initFunctor N).obj K) :=
  Fin.lastCases (motive := fun j ↦ K j ⟶ (snocFunctor v).obj ((initFunctor N).obj K) j)
    (f ≫ eqToHom (snocFunctor_obj_last v _).symm)
    fun j ↦ eqToHom (snocFunctor_obj_castSucc v ((initFunctor N).obj K) j).symm

/-- The last place of `snocMap`. -/
theorem snocMap_last (K : Fin (N + 1) → SimplexCategory) (f : K (Fin.last N) ⟶ v) :
    snocMap K f (Fin.last N) = f ≫ eqToHom (snocFunctor_obj_last v _).symm :=
  Fin.lastCases_last

/-- The other places of `snocMap`. -/
theorem snocMap_castSucc (K : Fin (N + 1) → SimplexCategory) (f : K (Fin.last N) ⟶ v)
    (j : Fin N) :
    snocMap K f j.castSucc =
      eqToHom (snocFunctor_obj_castSucc v ((initFunctor N).obj K) j).symm :=
  Fin.lastCases_castSucc j

/-- `snocMap` is natural. -/
theorem comp_snocMap {K K' : Fin (N + 1) → SimplexCategory} (g : K ⟶ K')
    (f : K' (Fin.last N) ⟶ v) :
    g ≫ snocMap K' f =
      snocMap K (g (Fin.last N) ≫ f) ≫ (snocFunctor v).map ((initFunctor N).map g) := by
  funext j
  change g j ≫ snocMap K' f j = snocMap K _ j ≫ (snocFunctor v).map _ j
  induction j using Fin.lastCases with
  | last => simp [snocMap_last, snocFunctor_map_last]
  | cast j =>
    rw [snocMap_castSucc, snocMap_castSucc, snocFunctor_map_castSucc]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

variable (v)

/-- The beginning of a multi-index followed by `v` is that multi-index. -/
def initSnoc (a : Fin N → SimplexCategory) : (initFunctor N).obj ((snocFunctor v).obj a) ⟶ a :=
  fun j ↦ eqToHom (snocFunctor_obj_castSucc v a j)

/-- `initSnoc` is natural. -/
theorem initSnoc_naturality {a b : Fin N → SimplexCategory} (g : a ⟶ b) :
    (initFunctor N).map ((snocFunctor v).map g) ≫ initSnoc v b = initSnoc v a ≫ g := by
  funext j
  change (snocFunctor v).map g j.castSucc ≫ eqToHom _ = eqToHom _ ≫ g j
  simp [snocFunctor_map_castSucc]

/-- The simplices of a new last direction of the simplex `v`. -/
def lastSimplex : Diagram (N + 1) :=
  (Pi.eval (fun _ : Fin (N + 1) ↦ SimplexCategory) (Fin.last N)).op ⋙
    (yoneda.obj v ⋙ uliftFunctor.{0, 0}) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- **Products with the simplex `v` in a new last direction.** -/
def timesLast : Diagram N ⥤ Diagram (N + 1) :=
  (Functor.whiskeringLeft _ _ SSet.{0}).obj (initFunctor N).op ⋙ tensorRight (lastSimplex v)

/-- The unit of the product with the simplex `v`: a diagram at the beginning of a multi-index
ending in `v`, with the identity in the last place. -/
def timesLastUnit : 𝟭 (Diagram N) ⟶
    timesLast v ⋙ (Functor.whiskeringLeft _ _ SSet.{0}).obj (snocFunctor v).op where
  app := fun A ↦
    { app := fun a ↦
        { app := fun l ↦ ↾fun x ↦ ((A.map (initSnoc v a.unop).op).app l x,
            ULift.up (eqToHom (snocFunctor_obj_last v a.unop)))
          naturality := fun l l' f ↦ by
            ext x : 3
            refine Prod.ext ?_ rfl
            exact (NatTrans.naturality_apply (A.map (initSnoc v a.unop).op) f x :) }
      naturality := fun a b g ↦ by
        ext l x : 4
        refine Prod.ext ?_ ?_
        · change (A.map (initSnoc v b.unop).op).app l ((A.map g).app l x) =
            (A.map ((initFunctor N).map ((snocFunctor v).map g.unop)).op).app l
              ((A.map (initSnoc v a.unop).op).app l x)
          rw [← Quiver.Hom.op_unop g]
          simp only [← NatTrans.comp_app_apply, ← A.map_comp, ← op_comp]
          rw [initSnoc_naturality, Quiver.Hom.op_unop]
        · refine ULift.ext _ _ ?_
          change eqToHom (snocFunctor_obj_last v b.unop) =
            (snocFunctor v).map g.unop (Fin.last N) ≫
              eqToHom (snocFunctor_obj_last v a.unop)
          simp [snocFunctor_map_last] }
  naturality := fun A B α ↦ by
    refine NatTrans.ext (funext fun a ↦ NatTrans.ext (funext fun l ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ ?_))
    refine Prod.ext ?_ rfl
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (α.naturality (initSnoc v a.unop).op) l) x).symm :)

/-- The counit of the product with the simplex `v`: a map of the last place to `v` restricts to
the last place `v`. -/
def timesLastCounit : (Functor.whiskeringLeft _ _ SSet.{0}).obj (snocFunctor v).op ⋙ timesLast v ⟶
    𝟭 (Diagram (N + 1)) where
  app := fun Z ↦
    { app := fun K ↦
        { app := fun l ↦ ↾fun p ↦ (Z.map (snocMap (v := v) K.unop p.2.down).op).app l p.1
          naturality := fun l l' f ↦ by
            ext p : 3
            exact NatTrans.naturality_apply
              (Z.map (snocMap (v := v) K.unop p.2.down).op) f p.1 }
      naturality := fun K K' g ↦ by
        ext l p : 4
        change (Z.map (snocMap K'.unop (g.unop (Fin.last N) ≫ p.2.down)).op).app l
            ((Z.map ((snocFunctor v).map ((initFunctor N).map g.unop)).op).app l p.1) =
          (Z.map g).app l ((Z.map (snocMap K.unop p.2.down).op).app l p.1)
        rw [← Quiver.Hom.op_unop g]
        simp only [← NatTrans.comp_app_apply, ← Z.map_comp, ← op_comp, Quiver.Hom.unop_op]
        rw [comp_snocMap g.unop p.2.down] }
  naturality := fun Z Z' α ↦ by
    refine NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun l ↦
      ConcreteCategory.hom_ext _ _ fun p ↦ ?_))
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (α.naturality (snocMap (v := v) K.unop p.2.down).op) l) p.1).symm :)

/-- **Restriction to the indices with last place `v` is right adjoint to the product with the
simplex `v` in a new last direction.** -/
def timesLastAdjunction :
    timesLast (N := N) v ⊣ (Functor.whiskeringLeft _ _ SSet.{0}).obj (snocFunctor v).op :=
  Adjunction.mkOfUnitCounit
    { unit := timesLastUnit v
      counit := timesLastCounit v
      left_triangle := by
        refine NatTrans.ext (funext fun A ↦ NatTrans.ext (funext fun K ↦
          NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)))
        refine Prod.ext ?_ ?_
        · change (A.map ((initFunctor N).map (snocMap K.unop p.2.down)).op).app l
            ((A.map (initSnoc v ((initFunctor N).obj K.unop)).op).app l p.1) = p.1
          rw [← NatTrans.comp_app_apply, ← A.map_comp, ← op_comp]
          have h : (initFunctor N).map (snocMap K.unop p.2.down) ≫
              initSnoc v ((initFunctor N).obj K.unop) = 𝟙 _ := funext fun j ↦ by
            change snocMap K.unop p.2.down j.castSucc ≫ eqToHom _ = 𝟙 _
            erw [snocMap_castSucc]
            exact eqToHom_trans _ _
          rw [h, op_id, A.map_id]
          rfl
        · refine ULift.ext _ _ ?_
          change snocMap K.unop p.2.down (Fin.last N) ≫
            eqToHom (snocFunctor_obj_last v ((initFunctor N).obj K.unop)) = p.2.down
          erw [snocMap_last, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      right_triangle := by
        refine NatTrans.ext (funext fun Z ↦ NatTrans.ext (funext fun a ↦
          NatTrans.ext (funext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)))
        change (Z.map (snocMap ((snocFunctor v).obj a.unop)
            (eqToHom (snocFunctor_obj_last v a.unop))).op).app l
          ((Z.map ((snocFunctor v).map (initSnoc v a.unop)).op).app l x) = x
        rw [← NatTrans.comp_app_apply, ← Z.map_comp, ← op_comp]
        have h : snocMap ((snocFunctor v).obj a.unop) (eqToHom (snocFunctor_obj_last v a.unop)) ≫
            (snocFunctor v).map (initSnoc v a.unop) = 𝟙 _ := funext fun j ↦ by
          change snocMap _ _ j ≫ (snocFunctor v).map _ j = 𝟙 _
          induction j using Fin.lastCases with
          | last => simp [snocMap_last, snocFunctor_map_last]
          | cast j =>
            rw [snocMap_castSucc, snocFunctor_map_castSucc]
            erw [eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_refl]
        rw [h, op_id, Z.map_id]
        rfl }

instance {A B : Diagram N} (α : A ⟶ B) [Mono α] : Mono ((timesLast v).map α) :=
  have : ∀ K, Mono (((timesLast v).map α).app K) := fun K ↦
    (⟨fun f g w ↦ CartesianMonoidalCategory.hom_ext _ _
      ((cancel_mono (α.app ((initFunctor N).op.obj K))).1 (by
        simpa using w =≫ CartesianMonoidalCategory.fst _ _))
      (by simpa using w =≫ CartesianMonoidalCategory.snd _ _)⟩ :
        Mono (α.app ((initFunctor N).op.obj K) ▷ (lastSimplex v).obj K))
  NatTrans.mono_of_mono_app _

variable {v}

/-- **Restrictions of targets to a last place are targets.** -/
theorem IsTarget.comp_snocFunctor {Z : Diagram (N + 1)} (hZ : IsTarget Z) :
    IsTarget ((snocFunctor v).op ⋙ Z) where
  fibrant A B i hi hw u := by
    obtain ⟨w, hw'⟩ := hZ.fibrant ((timesLast v).map i) inferInstance
      (fun K ↦ (hw ((initFunctor N).op.obj K)).whiskerRight _)
      (((timesLastAdjunction v).homEquiv A Z).symm u)
    exact ⟨(timesLastAdjunction v).homEquiv B Z w,
      ((timesLastAdjunction v).homEquiv_naturality_left i w).symm.trans
        ((congrArg ((timesLastAdjunction v).homEquiv A Z) hw').trans
          (Equiv.apply_symm_apply _ u))⟩
  segal := ⟨fun K ↦ hZ.segal.isKan _, fun i K ↦ by
    have h : (Functor.pi' fun j ↦ if j = i then 𝟭 SimplexCategory
          else (Functor.const SimplexCategory).obj (K j)) ⋙ snocFunctor v =
        Functor.pi' fun j ↦ if j = i.castSucc then 𝟭 SimplexCategory
          else (Functor.const SimplexCategory).obj
            ((Fin.snoc K v : Fin (N + 1) → SimplexCategory) j) := by
      refine Functor.pi_ext _ _ fun j ↦ ?_
      rw [Functor.assoc]
      induction j using Fin.lastCases with
      | last => simp [snocFunctor_comp_eval_last, Functor.pi'_eval,
          (Fin.castSucc_lt_last i).ne']; rfl
      | cast j => simp [snocFunctor_comp_eval_castSucc, Functor.pi'_eval, Fin.castSucc_inj]
    have e : Canon.MultiSimplicialSpace.direction ((snocFunctor v).op ⋙ Z) i K =
        Canon.MultiSimplicialSpace.direction Z i.castSucc (Fin.snoc K v) :=
      congrArg (fun F : SimplexCategory ⥤ (Fin (N + 1) → SimplexCategory) ↦ F.op ⋙ Z) h
    exact e ▸ hZ.segal.isSegal _ _⟩

/-- **Products of local monomorphisms with a simplex in a new last direction are local.** -/
theorem IsLocal.timesLast {A B : Diagram N} {α : A ⟶ B} [Mono α] (hα : IsLocal α) :
    IsLocal ((Local.timesLast v).map α) := by
  refine isLocal_of_llp ?_
  rintro _ _ _ ⟨C, hC, _, _, i⟩
  rw [(timesLastAdjunction v).hasLiftingProperty_iff]
  exact hα.llp _ (.intro ((snocFunctor v).op ⋙ C) hC.comp_snocFunctor _ _ i)

end TangleGeneral.Local
