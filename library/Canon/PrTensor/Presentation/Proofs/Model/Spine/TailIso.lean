import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeGenerator
import Canon.PrTensor.Presentation.Proofs.Model.Spine.Tail

/-!
# Constraints of a tail

Associators and unitors for the actions of a tail are produced from their components on pure
tensors by the universal property. Where the last point occurs they agree with the constraints of
the end datum.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]

attribute [local instance] Collage.lastMonoidal Collage.lastRightAction Collage.edgeAction

namespace Tail

open PairPresentation

section Squares

universe v v' u₁ v₁ u₂ v₂

variable {E : Type v'} [Category.{v} E] {a b c d e : E}

theorem square_inv (M : a ≅ b) (M' : b ≅ c) (A : c ⟶ d) (R : a ⟶ e) (M'' : e ≅ d)
    (p : M.hom ≫ M'.hom ≫ A = R ≫ M''.hom) : (M'.inv ≫ M.inv) ≫ R = A ≫ M''.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, ← p]
  simp

theorem pentagon_inv {q : E} (M : a ≅ b) (A : b ≅ q) (A' : a ≅ c) (C : c ≅ d) (G : d ≅ q)
    (p : M.hom ≫ A.hom = A'.hom ≫ C.hom ≫ G.hom) :
    A.inv ≫ M.inv ≫ A'.hom = G.inv ≫ C.inv ≫ 𝟙 c := by
  have p' := congrArg (fun f ↦ M.inv ≫ f ≫ G.inv ≫ C.inv) p
  simp only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Category.comp_id] at p'
  rw [← p']
  simp

theorem balance_inv (M : a ≅ b) (R : b ⟶ c) (R' : a ⟶ d) (G : d ≅ e) (N : c ≅ e)
    (p : M.hom ≫ R = R' ≫ G.hom ≫ N.inv) : R ≫ N.hom ≫ G.inv = M.inv ≫ R' := by
  rw [Iso.eq_inv_comp, reassoc_of% p]
  simp

theorem map_id_app_comp {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]
    (F : X ⥤ Y ⥤ E) (x : X) (y : Y) {z : E} (f : (F.obj x).obj y ⟶ z) :
    (F.map (𝟙 x)).app y ≫ f = f := by
  simp

end Squares

variable {B : Collage k (WithTop I)} {D : EndDatum B.lastPoint} (T : Tail B D)

/-- The action on the edge is universal. -/
theorem edgeProduct_universal :
    (edgeProduct (B := B) (D := D)).IsBalancedDeligneKellyProduct := by
  have h₁ : ∀ c : B.Last,
      IsCocontinuousLinear k (MonoidalLeftAction.actionLeft D.edge.Obj c) := D.act_left
  have h₂ : ∀ n : D.edge.Obj,
      IsCocontinuousLinear k (MonoidalLeftAction.actionRight B.Last n) := D.act_right
  exact BalancedFunctor.isBalancedDeligneKellyProduct_ofLeftAction h₁ h₂

/-- Composition through the top element is a balanced Deligne–Kelly product at every point. -/
theorem productTop_universal : ∀ x, (T.productTop x).IsBalancedDeligneKellyProduct
  | none => edgeProduct_universal
  | some x => T.product_universal x

/-- Composition with a morphism of the collage is presented by that morphism. -/
theorem isPresented_actMap {x y : WithTop I} (h : x ≤ y) {X X' : B.Cell x y h} (f : X ⟶ X') :
    IsPresented (T.actPresentation h X) (T.actPresentation h X') ((T.actTop h).map f)
      (fun W ↦ B.mulRight h le_top f W) fun _ ↦ 𝟙 _ := fun W n ↦ by
  refine (T.actTopIso_param h f W n).trans (congrArg (_ ≫ ·) ?_)
  exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm

/-- Composition with a morphism of the end is presented by that morphism. -/
theorem isPresented_ractMap (x : WithTop I) {t t' : D.last.Obj} (e : t ⟶ t') :
    IsPresented (T.ractPresentation x t) (T.ractPresentation x t') ((T.ractTop x).flip.map e)
      (fun _ ↦ 𝟙 _) fun n ↦ (D.ract.obj n).map e := fun W n ↦ by
  refine (T.ractTopIso_param x W n e).trans (congrArg (_ ≫ ·) ?_)
  simp [ractPresentation]

theorem exists_assocR {x y z : WithTop I} (h : x ≤ y) (h' : y ≤ z) (X : B.Cell x y h)
    (Y : B.Cell y z h') :
    ∃ e : (T.actPresentation (h.trans h') (B.mul h h' X Y)).functor ≅
      ((T.actPresentation h' Y).comp (T.actPresentation h X)).functor,
      IsPresented _ _ e.hom (fun W ↦ (B.assoc h h' le_top X Y W).hom) fun _ ↦ 𝟙 _ :=
  exists_isPresented_iso (S := T.actPresentation (h.trans h') (B.mul h h' X Y))
    (T := (T.actPresentation h' Y).comp (T.actPresentation h X))
    (T.productTop_universal z) (fun W ↦ B.assoc h h' le_top X Y W)
    (fun _ ↦ Iso.refl _) (fun c ↦ 𝟙 c)
    (fun g ↦ B.assoc_naturality_right h h' le_top X Y g)
    (fun g ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun W c ↦ by
      change (B.assoc h h' le_top X Y (B.mul le_top le_rfl W c)).hom ≫
          B.mulLeft h le_top X (B.assoc h' le_top le_rfl Y W c).inv ≫
            (B.assoc h le_top le_rfl X (B.mul h' le_top Y W) c).inv =
        (B.assoc (h.trans h') le_top le_rfl (B.mul h h' X Y) W c).inv ≫
          B.mulRight le_top le_rfl (B.assoc h h' le_top X Y W).hom c ≫
            B.mulLeft le_top le_rfl (B.mul h le_top X (B.mul h' le_top Y W)) (𝟙 c)
      have p := B.pentagon h h' le_top le_rfl X Y W c
      rw [Iso.eq_inv_comp, ← reassoc_of% p]
      simp [Collage.mulLeft, Collage.mulRight])
    (fun c n ↦ by simp [actPresentation, PairPresentation.comp])

theorem exists_middle {x y : WithTop I} (h : x ≤ y) (X : B.Cell x y h) (t : D.last.Obj) :
    ∃ e : ((T.actPresentation h X).comp (T.ractPresentation x t)).functor ≅
      ((T.ractPresentation y t).comp (T.actPresentation h X)).functor,
      IsPresented _ _ e.hom (fun _ ↦ 𝟙 _) fun _ ↦ 𝟙 _ :=
  exists_isPresented_iso (S := (T.actPresentation h X).comp (T.ractPresentation x t))
    (T := (T.ractPresentation y t).comp (T.actPresentation h X))
    (T.productTop_universal y) (fun _ ↦ Iso.refl _) (fun _ ↦ Iso.refl _)
    (fun c ↦ 𝟙 c)
    (fun g ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun g ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun W c ↦ by
      simp only [actPresentation, Functor.id_obj, ractPresentation, PairPresentation.comp,
        Functor.comp_obj, Functor.flip_obj_obj, Iso.refl_hom, Functor.mapIso_refl, Category.id_comp,
        Iso.trans_refl, MonoidalRightAction.id_actionHomLeft, MonoidalRightAction.actionHomRight_id,
        Category.comp_id]
      exact Category.id_comp _)
    (fun c n ↦ by
      simp only [actPresentation, Functor.id_obj, ractPresentation, PairPresentation.comp,
        Functor.comp_obj, Functor.flip_obj_obj, Functor.mapIso_refl, Iso.refl_hom, Category.comp_id,
        MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.actionHomRight_id, Iso.refl_trans,
        Category.id_comp]
      exact Category.comp_id _)

theorem exists_ractAssoc (x : WithTop I) (t t' : D.last.Obj) :
    ∃ e : ((T.ractPresentation x t).comp (T.ractPresentation x t')).functor ≅
      (T.ractPresentation x ((D.mul.obj t).obj t')).functor,
      IsPresented _ _ e.hom (fun _ ↦ 𝟙 _) fun n ↦ (D.ractAssoc n t t').hom :=
  exists_isPresented_iso (S := (T.ractPresentation x t).comp (T.ractPresentation x t'))
    (T := T.ractPresentation x ((D.mul.obj t).obj t'))
    (T.productTop_universal x) (fun _ ↦ Iso.refl _)
    (fun n ↦ D.ractAssoc n t t') (fun c ↦ 𝟙 c)
    (fun g ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun g ↦ D.ractAssoc_left g t t')
    (fun W c ↦ by simp [ractPresentation, PairPresentation.comp])
    (fun c n ↦ by
      change ((D.middle c ((D.ract.obj n).obj t) t').inv ≫
          (D.ract.map (D.middle c n t).inv).app t') ≫ (D.ractAssoc ((D.act.obj c).obj n) t t').hom =
        (D.act.map (𝟙 c)).app _ ≫ (D.act.obj c).map (D.ractAssoc n t t').hom ≫
          (D.middle c n ((D.mul.obj t).obj t')).inv
      exact (square_inv ((D.ract.mapIso (D.middle c n t)).app t')
        (D.middle c ((D.ract.obj n).obj t) t') ((D.act.obj c).map (D.ractAssoc n t t').hom)
        (D.ractAssoc ((D.act.obj c).obj n) t t').hom (D.middle c n ((D.mul.obj t).obj t'))
        (D.pentagon_middleRact c n t t')).trans (map_id_app_comp D.act _ _ _).symm)

theorem exists_actUnitor (x : WithTop I) :
    ∃ e : (T.actPresentation le_rfl (B.unit x)).functor ≅
      (PairPresentation.id (T.productTop x)).functor,
      IsPresented _ _ e.hom (fun W ↦ (B.lu le_top W).hom) fun _ ↦ 𝟙 _ :=
  exists_isPresented_iso (S := T.actPresentation le_rfl (B.unit x))
    (T := PairPresentation.id (T.productTop x))
    (T.productTop_universal x) (fun W ↦ B.lu le_top W) (fun _ ↦ Iso.refl _)
    (fun c ↦ 𝟙 c)
    (fun g ↦ B.lu_naturality le_top g)
    (fun g ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun W c ↦ by
      change (B.lu le_top (B.mul le_top le_rfl W c)).hom ≫ 𝟙 _ =
        (B.assoc le_rfl le_top le_rfl (B.unit x) W c).inv ≫
          B.mulRight le_top le_rfl (B.lu le_top W).hom c ≫ B.mulLeft le_top le_rfl W (𝟙 c)
      rw [Iso.eq_inv_comp, ← B.assoc_lu]
      simp [Collage.mulLeft])
    (fun c n ↦ by simp [actPresentation, PairPresentation.id])

theorem exists_ractUnitor (x : WithTop I) :
    ∃ e : (T.ractPresentation x D.unit).functor ≅ (PairPresentation.id (T.productTop x)).functor,
      IsPresented _ _ e.hom (fun _ ↦ 𝟙 _) fun n ↦ (D.ractUnitor.app n).hom :=
  exists_isPresented_iso (S := T.ractPresentation x D.unit)
    (T := PairPresentation.id (T.productTop x))
    (T.productTop_universal x) (fun _ ↦ Iso.refl _)
    (fun n ↦ D.ractUnitor.app n) (fun c ↦ 𝟙 c)
    (fun g ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun g ↦ D.ractUnitor.hom.naturality g)
    (fun W c ↦ by simp [ractPresentation, PairPresentation.id])
    (fun c n ↦ by
      change (D.middle c n D.unit).inv ≫ D.ractUnitor.hom.app ((D.act.obj c).obj n) =
        (D.act.map (𝟙 c)).app _ ≫ (D.act.obj c).map (D.ractUnitor.hom.app n) ≫ 𝟙 _
      refine Eq.trans ?_ (map_id_app_comp D.act _ _ _).symm
      rw [← D.middle_unit c n]
      simp)

/-- The actions of the collage associate. -/
def assocR : ∀ {x y z : WithTop I} (h : x ≤ y) (h' : y ≤ z) (X : B.Cell x y h)
    (Y : B.Cell y z h'),
    (T.actTop (h.trans h')).obj (B.mul h h' X Y) ≅
      (T.actTop h').obj Y ⋙ (T.actTop h).obj X
  | _, _, none, h, _, X, Y =>
    NatIso.ofComponents (fun n ↦ (T.actTopIso h X Y n).symm)
      (fun e ↦ (Iso.eq_inv_comp _).mpr ((Category.assoc _ _ _).symm.trans
        ((Iso.comp_inv_eq _).mpr (T.actTopIso_right h X Y e).symm)))
  | _, _, some _, h, h', X, Y => (T.exists_assocR h h' X Y).choose

/-- The two actions commute. -/
def middle : ∀ {x y : WithTop I} (h : x ≤ y) (X : B.Cell x y h) (t : D.last.Obj),
    (T.actTop h).obj X ⋙ (T.ractTop x).flip.obj t ≅
      (T.ractTop y).flip.obj t ⋙ (T.actTop h).obj X
  | x, none, _, X, t =>
    NatIso.ofComponents (fun n ↦ T.ractTopIso x X n t) fun e ↦ T.ractTopIso_right x X e t
  | _, some _, h, X, t => (T.exists_middle h X t).choose

/-- The action of the end associates. -/
def ractAssoc : ∀ (x : WithTop I) (t t' : D.last.Obj),
    (T.ractTop x).flip.obj t ⋙ (T.ractTop x).flip.obj t' ≅
      (T.ractTop x).flip.obj ((D.mul.obj t).obj t')
  | none, t, t' =>
    NatIso.ofComponents (fun n ↦ D.ractAssoc n t t') fun e ↦ D.ractAssoc_left e t t'
  | some x, t, t' => (T.exists_ractAssoc (x : WithTop I) t t').choose

/-- The units of the collage act trivially. -/
def actUnitor : ∀ x : WithTop I, (T.actTop (le_refl x)).obj (B.unit x) ≅ 𝟭 (T.catTop x).Obj
  | none => D.actUnitor
  | some x => (T.exists_actUnitor (x : WithTop I)).choose

/-- The unit of the end acts trivially. -/
def ractUnitor : ∀ x : WithTop I, (T.ractTop x).flip.obj D.unit ≅ 𝟭 (T.catTop x).Obj
  | none => D.ractUnitor
  | some x => (T.exists_ractUnitor (x : WithTop I)).choose

theorem isPresented_assocR : ∀ {x y z : WithTop I} (h : x ≤ y) (h' : y ≤ z) (X : B.Cell x y h)
    (Y : B.Cell y z h'),
    IsPresented (T.actPresentation (h.trans h') (B.mul h h' X Y))
      ((T.actPresentation h' Y).comp (T.actPresentation h X)) (T.assocR h h' X Y).hom
      (fun W ↦ (B.assoc h h' le_top X Y W).hom) fun _ ↦ 𝟙 _
  | x, y, none, h, h', X, Y => fun W n ↦ by
      change (T.actTopIso h X Y ((D.act.obj W).obj n)).inv ≫
          ((T.actTop h).obj X).map ((T.productTop y).balance Y W n).inv ≫
            (T.actTopIso h X (B.mul h' le_top Y W) n).hom =
        ((T.productTop x).balance (B.mul h h' X Y) W n).inv ≫
          ((T.productTop x).toFunctor.map (B.assoc h h' le_top X Y W).hom).app n ≫
            ((T.productTop x).toFunctor.obj _).map (𝟙 n)
      refine (pentagon_inv (((T.actTop h).obj X).mapIso ((T.productTop y).balance Y W n))
        (T.actTopIso h X Y ((D.act.obj W).obj n)) (T.actTopIso h X (B.mul h' le_top Y W) n)
        (((T.productTop x).toFunctor.mapIso (B.assoc h h' le_top X Y W).symm).app n)
        ((T.productTop x).balance (B.mul h h' X Y) W n)
        (T.actTopIso_balance h X Y W n)).trans (congrArg (fun f ↦ _ ≫ _ ≫ f) ?_)
      exact (CategoryTheory.Functor.map_id _ _).symm
  | _, _, some _, h, h', X, Y => (T.exists_assocR h h' X Y).choose_spec

theorem isPresented_middle : ∀ {x y : WithTop I} (h : x ≤ y) (X : B.Cell x y h)
    (t : D.last.Obj),
    IsPresented ((T.actPresentation h X).comp (T.ractPresentation x t))
      ((T.ractPresentation y t).comp (T.actPresentation h X)) (T.middle h X t).hom
      (fun _ ↦ 𝟙 _) fun _ ↦ 𝟙 _
  | x, none, _, X, t => fun W n ↦ by
      change (T.ractTopIso x X ((D.act.obj W).obj n) t).hom ≫
          ((T.productTop x).toFunctor.obj X).map (D.middle W n t).hom ≫
            ((T.productTop x).balance X W ((D.ract.obj n).obj t)).inv =
        (((T.ractTop x).map ((T.productTop x).balance X W n).inv).app t ≫
          (T.ractTopIso x (B.mul le_top le_rfl X W) n t).hom) ≫
            ((T.productTop x).toFunctor.map (𝟙 _)).app _ ≫
              ((T.productTop x).toFunctor.obj _).map (𝟙 _)
      refine (balance_inv (((T.ractTop x).mapIso ((T.productTop x).balance X W n)).app t)
        (T.ractTopIso x X ((D.act.obj W).obj n) t).hom
        (T.ractTopIso x (B.mul le_top le_rfl X W) n t).hom
        ((T.productTop x).balance X W ((D.ract.obj n).obj t))
        (((T.productTop x).toFunctor.obj X).mapIso (D.middle W n t))
        (T.ractTopIso_balance x X W n t)).trans ?_
      refine ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)).symm
      exact (map_id_app_comp _ _ _ _).trans (CategoryTheory.Functor.map_id _ _)
  | _, some _, h, X, t => (T.exists_middle h X t).choose_spec

theorem isPresented_ractAssoc : ∀ (x : WithTop I) (t t' : D.last.Obj),
    IsPresented ((T.ractPresentation x t).comp (T.ractPresentation x t'))
      (T.ractPresentation x ((D.mul.obj t).obj t')) (T.ractAssoc x t t').hom
      (fun _ ↦ 𝟙 _) fun n ↦ (D.ractAssoc n t t').hom
  | none, t, t' => fun W n ↦ by
      change (D.ractAssoc ((D.act.obj W).obj n) t t').hom ≫
          (D.middle W n ((D.mul.obj t).obj t')).hom =
        ((D.ract.map (D.middle W n t).hom).app t' ≫
          (D.middle W ((D.ract.obj n).obj t) t').hom) ≫
            (D.act.map (𝟙 W)).app _ ≫ (D.act.obj W).map (D.ractAssoc n t t').hom
      refine (D.pentagon_middleRact W n t t').symm.trans ((Category.assoc _ _ _).symm.trans ?_)
      exact congrArg (_ ≫ ·) (map_id_app_comp D.act _ _ _).symm
  | some x, t, t' => (T.exists_ractAssoc (x : WithTop I) t t').choose_spec

theorem isPresented_actUnitor : ∀ x : WithTop I,
    IsPresented (T.actPresentation le_rfl (B.unit x)) (PairPresentation.id (T.productTop x))
      (T.actUnitor x).hom (fun W ↦ (B.lu le_top W).hom) fun _ ↦ 𝟙 _
  | none => fun W n ↦ by
      change D.actUnitor.hom.app ((D.act.obj W).obj n) ≫ 𝟙 _ =
        (D.actAssoc (B.unit ⊤) W n).inv ≫ (D.act.map (B.lu le_rfl W).hom).app n ≫
          (D.act.obj W).map (𝟙 n)
      let := D.leftAction
      have l := MonoidalLeftAction.leftUnitor_actionHom (C := B.Last) W n
      change (D.act.map (B.lu le_rfl W).hom).app n =
        (D.actAssoc (B.unit ⊤) W n).hom ≫ D.actUnitor.hom.app ((D.act.obj W).obj n) at l
      refine (Category.comp_id _).trans ((Iso.eq_inv_comp _).mpr (l.symm.trans ?_))
      exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm
  | some x => (T.exists_actUnitor (x : WithTop I)).choose_spec

theorem isPresented_ractUnitor : ∀ x : WithTop I,
    IsPresented (T.ractPresentation x D.unit) (PairPresentation.id (T.productTop x))
      (T.ractUnitor x).hom (fun _ ↦ 𝟙 _) fun n ↦ (D.ractUnitor.app n).hom
  | none => fun W n ↦ by
      change D.ractUnitor.hom.app ((D.act.obj W).obj n) ≫ 𝟙 _ =
        (D.middle W n D.unit).hom ≫ (D.act.map (𝟙 W)).app _ ≫
          (D.act.obj W).map (D.ractUnitor.hom.app n)
      refine (Category.comp_id _).trans ((D.middle_unit W n).symm.trans ?_)
      exact congrArg (_ ≫ ·) (map_id_app_comp D.act _ _ _).symm
  | some x => (T.exists_ractUnitor (x : WithTop I)).choose_spec

end Tail

end BraidedDualizability.TensModel

end
