import Canon.PrTensor.Presentation.Proofs.Model.Spine.TailIso

/-!
# Coherence of the constraints of a tail

Naturality, pentagons and triangles for a tail hold because cocontinuous transformations out of a
balanced Deligne–Kelly product are determined by what presents them on the two factors.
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

variable {B : Collage k (WithTop I)} {D : EndDatum B.lastPoint} (T : Tail B D)

theorem assocR_naturality_left {x y z : WithTop I} (h : x ≤ y) (h' : y ≤ z)
    {X X' : B.Cell x y h} (f : X ⟶ X') (Y : B.Cell y z h') (Z : (T.catTop z).Obj) :
    ((T.actTop (h.trans h')).map (B.mulRight h h' f Y)).app Z ≫ (T.assocR h h' X' Y).hom.app Z =
      (T.assocR h h' X Y).hom.app Z ≫ ((T.actTop h).map f).app (((T.actTop h').obj Y).obj Z) :=
  NatTrans.congr_app (IsPresented.unique (T.productTop_universal z)
    ((T.isPresented_actMap _ (B.mulRight h h' f Y)).comp (T.isPresented_assocR h h' X' Y))
    ((T.isPresented_assocR h h' X Y).comp
      ((T.isPresented_actMap h f).whiskerLeft (T.actPresentation h' Y)))
    (fun W ↦ B.assoc_naturality_left h h' le_top f Y W) fun _ ↦ rfl) Z

theorem assocR_naturality_middle {x y z : WithTop I} (h : x ≤ y) (h' : y ≤ z)
    (X : B.Cell x y h) {Y Y' : B.Cell y z h'} (g : Y ⟶ Y') (Z : (T.catTop z).Obj) :
    ((T.actTop (h.trans h')).map (B.mulLeft h h' X g)).app Z ≫ (T.assocR h h' X Y').hom.app Z =
      (T.assocR h h' X Y).hom.app Z ≫
        ((T.actTop h).obj X).map (((T.actTop h').map g).app Z) :=
  NatTrans.congr_app (IsPresented.unique (T.productTop_universal z)
    ((T.isPresented_actMap _ (B.mulLeft h h' X g)).comp (T.isPresented_assocR h h' X Y'))
    ((T.isPresented_assocR h h' X Y).comp
      ((T.isPresented_actMap h' g).whiskerRight (T.actPresentation h X)))
    (fun W ↦ B.assoc_naturality_middle h h' le_top X g W) fun _ ↦ rfl) Z

theorem middle_naturality_left {x y : WithTop I} (h : x ≤ y) {X X' : B.Cell x y h} (f : X ⟶ X')
    (Z : (T.catTop y).Obj) (t : D.last.Obj) :
    ((T.ractTop x).map (((T.actTop h).map f).app Z)).app t ≫ (T.middle h X' t).hom.app Z =
      (T.middle h X t).hom.app Z ≫ ((T.actTop h).map f).app (((T.ractTop y).obj Z).obj t) :=
  NatTrans.congr_app (IsPresented.unique (T.productTop_universal y)
    (((T.isPresented_actMap h f).whiskerRight (T.ractPresentation x t)).comp
      (T.isPresented_middle h X' t))
    ((T.isPresented_middle h X t).comp
      ((T.isPresented_actMap h f).whiskerLeft (T.ractPresentation y t)))
    (fun W ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun n ↦ by simp [ractPresentation, actPresentation, PairPresentation.comp])) Z

theorem middle_naturality_right {x y : WithTop I} (h : x ≤ y) (X : B.Cell x y h)
    (Z : (T.catTop y).Obj) {t t' : D.last.Obj} (e : t ⟶ t') :
    ((T.ractTop x).obj (((T.actTop h).obj X).obj Z)).map e ≫ (T.middle h X t').hom.app Z =
      (T.middle h X t).hom.app Z ≫ ((T.actTop h).obj X).map (((T.ractTop y).obj Z).map e) :=
  NatTrans.congr_app (IsPresented.unique (T.productTop_universal y)
    (((T.isPresented_ractMap x e).whiskerLeft (T.actPresentation h X)).comp
      (T.isPresented_middle h X t'))
    ((T.isPresented_middle h X t).comp
      ((T.isPresented_ractMap y e).whiskerRight (T.actPresentation h X)))
    (fun W ↦ by simp [ractPresentation, actPresentation, PairPresentation.comp])
    (fun n ↦ (Category.comp_id _).trans (Category.id_comp _).symm)) Z

theorem ractAssoc_naturality_middle (x : WithTop I) (Z : (T.catTop x).Obj)
    {t t' : D.last.Obj} (g : t ⟶ t') (s : D.last.Obj) :
    ((T.ractTop x).map (((T.ractTop x).obj Z).map g)).app s ≫ (T.ractAssoc x t' s).hom.app Z =
      (T.ractAssoc x t s).hom.app Z ≫ ((T.ractTop x).obj Z).map ((D.mul.map g).app s) :=
  NatTrans.congr_app (IsPresented.unique (T.productTop_universal x)
    (((T.isPresented_ractMap x g).whiskerRight (T.ractPresentation x s)).comp
      (T.isPresented_ractAssoc x t' s))
    ((T.isPresented_ractAssoc x t s).comp (T.isPresented_ractMap x ((D.mul.map g).app s)))
    (fun W ↦ by simp [ractPresentation, PairPresentation.comp])
    fun n ↦ D.ractAssoc_middle n g s) Z

theorem ractAssoc_naturality_right (x : WithTop I) (Z : (T.catTop x).Obj) (t : D.last.Obj)
    {s s' : D.last.Obj} (e : s ⟶ s') :
    ((T.ractTop x).obj (((T.ractTop x).obj Z).obj t)).map e ≫ (T.ractAssoc x t s').hom.app Z =
      (T.ractAssoc x t s).hom.app Z ≫ ((T.ractTop x).obj Z).map ((D.mul.obj t).map e) :=
  NatTrans.congr_app (IsPresented.unique (T.productTop_universal x)
    (((T.isPresented_ractMap x e).whiskerLeft (T.ractPresentation x t)).comp
      (T.isPresented_ractAssoc x t s'))
    ((T.isPresented_ractAssoc x t s).comp (T.isPresented_ractMap x ((D.mul.obj t).map e)))
    (fun W ↦ by simp [ractPresentation, PairPresentation.comp])
    fun n ↦ D.ractAssoc_right n t e) Z

/-- Pentagon for three cells of the collage. -/
theorem pentagon_assocR {w' x y z : WithTop I} (h : w' ≤ x) (h' : x ≤ y) (h'' : y ≤ z)
    (X : B.Cell w' x h) (Y : B.Cell x y h') (W : B.Cell y z h'') (Z : (T.catTop z).Obj) :
    ((T.actTop ((h.trans h').trans h'')).map (B.assoc h h' h'' X Y W).hom).app Z ≫
        (T.assocR h (h'.trans h'') X (B.mul h' h'' Y W)).hom.app Z ≫
          ((T.actTop h).obj X).map ((T.assocR h' h'' Y W).hom.app Z) =
      (T.assocR (h.trans h') h'' (B.mul h h' X Y) W).hom.app Z ≫
        (T.assocR h h' X Y).hom.app (((T.actTop h'').obj W).obj Z) := by
  have e := NatTrans.congr_app (IsPresented.unique (T.productTop_universal z)
    ((((T.isPresented_actMap _ (B.assoc h h' h'' X Y W).hom).comp
      (T.isPresented_assocR h (h'.trans h'') X (B.mul h' h'' Y W))).comp
      ((T.isPresented_assocR h' h'' Y W).whiskerRight (T.actPresentation h X))))
    (((T.isPresented_assocR (h.trans h') h'' (B.mul h h' X Y) W).comp
      ((T.isPresented_assocR h h' X Y).whiskerLeft (T.actPresentation h'' W))).comp
      (isPresented_associator_inv _ _ _))
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · refine (Category.assoc _ _ _).symm.trans (e.trans ?_)
    exact Category.comp_id _
  · refine Eq.trans ?_ (Category.comp_id _).symm
    exact (Category.assoc _ _ _).trans (B.pentagon h h' h'' le_top X Y W V)
  · simp [actPresentation, PairPresentation.comp]

/-- Pentagon for two cells of the collage and one of the end. -/
theorem pentagon_assocR_middle {x y z : WithTop I} (h : x ≤ y) (h' : y ≤ z)
    (X : B.Cell x y h) (Y : B.Cell y z h') (Z : (T.catTop z).Obj) (t : D.last.Obj) :
    ((T.ractTop x).map ((T.assocR h h' X Y).hom.app Z)).app t ≫
        (T.middle h X t).hom.app (((T.actTop h').obj Y).obj Z) ≫
          ((T.actTop h).obj X).map ((T.middle h' Y t).hom.app Z) =
      (T.middle (h.trans h') (B.mul h h' X Y) t).hom.app Z ≫
        (T.assocR h h' X Y).hom.app (((T.ractTop z).obj Z).obj t) := by
  have e := NatTrans.congr_app (IsPresented.unique (T.productTop_universal z)
    (((((T.isPresented_assocR h h' X Y).whiskerRight (T.ractPresentation x t)).comp
      (isPresented_associator _ _ _)).comp
      ((T.isPresented_middle h X t).whiskerLeft (T.actPresentation h' Y))).comp
      ((isPresented_associator_inv _ _ _).comp
        ((T.isPresented_middle h' Y t).whiskerRight (T.actPresentation h X))))
    (((T.isPresented_middle (h.trans h') (B.mul h h' X Y) t).comp
      ((T.isPresented_assocR h h' X Y).whiskerLeft (T.ractPresentation z t))).comp
      (isPresented_associator_inv _ _ _))
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · simp only [actPresentation, Functor.id_obj, ractPresentation, PairPresentation.comp,
      Functor.comp_obj, Functor.flip_obj_obj, Category.assoc, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.flip_obj_map, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id] at e
    exact e
  · simp [actPresentation, ractPresentation, PairPresentation.comp]
  · simp [actPresentation, ractPresentation, PairPresentation.comp]

/-- Pentagon for one cell of the collage and two of the end. -/
theorem pentagon_middle_ractAssoc {x y : WithTop I} (h : x ≤ y) (X : B.Cell x y h)
    (Z : (T.catTop y).Obj) (t t' : D.last.Obj) :
    ((T.ractTop x).map ((T.middle h X t).hom.app Z)).app t' ≫
        (T.middle h X t').hom.app (((T.ractTop y).obj Z).obj t) ≫
          ((T.actTop h).obj X).map ((T.ractAssoc y t t').hom.app Z) =
      (T.ractAssoc x t t').hom.app (((T.actTop h).obj X).obj Z) ≫
        (T.middle h X ((D.mul.obj t).obj t')).hom.app Z := by
  have e := NatTrans.congr_app (IsPresented.unique (T.productTop_universal y)
    (((((T.isPresented_middle h X t).whiskerRight (T.ractPresentation x t')).comp
      (isPresented_associator _ _ _)).comp
      ((T.isPresented_middle h X t').whiskerLeft (T.ractPresentation y t))).comp
      ((isPresented_associator_inv _ _ _).comp
        ((T.isPresented_ractAssoc y t t').whiskerRight (T.actPresentation h X))))
    ((isPresented_associator _ _ _).comp
      (((T.isPresented_ractAssoc x t t').whiskerLeft (T.actPresentation h X)).comp
        (T.isPresented_middle h X ((D.mul.obj t).obj t'))))
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · simp only [actPresentation, Functor.id_obj, ractPresentation, PairPresentation.comp,
      Functor.comp_obj, Functor.flip_obj_obj, Category.assoc, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.flip_obj_map, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Functor.associator_inv_app, Category.id_comp] at e
    exact e
  · simp [actPresentation, ractPresentation, PairPresentation.comp]
  · simp [actPresentation, ractPresentation, PairPresentation.comp]

/-- Pentagon for three cells of the end. -/
theorem pentagon_ractAssoc (x : WithTop I) (Z : (T.catTop x).Obj) (t t' t'' : D.last.Obj) :
    ((T.ractTop x).map ((T.ractAssoc x t t').hom.app Z)).app t'' ≫
        (T.ractAssoc x ((D.mul.obj t).obj t') t'').hom.app Z ≫
          ((T.ractTop x).obj Z).map (D.mulAssoc t t' t'').hom =
      (T.ractAssoc x t' t'').hom.app (((T.ractTop x).obj Z).obj t) ≫
        (T.ractAssoc x t ((D.mul.obj t').obj t'')).hom.app Z := by
  have e := NatTrans.congr_app (IsPresented.unique (T.productTop_universal x)
    ((((T.isPresented_ractAssoc x t t').whiskerRight (T.ractPresentation x t'')).comp
      (T.isPresented_ractAssoc x ((D.mul.obj t).obj t') t'')).comp
      (T.isPresented_ractMap x (D.mulAssoc t t' t'').hom))
    ((isPresented_associator _ _ _).comp
      (((T.isPresented_ractAssoc x t' t'').whiskerLeft (T.ractPresentation x t)).comp
        (T.isPresented_ractAssoc x t ((D.mul.obj t').obj t''))))
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · simp only [ractPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Functor.flip_obj_obj, Category.assoc, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.flip_obj_map, Functor.flip_map_app, Functor.associator_hom_app,
      Functor.whiskerLeft_app, Category.id_comp] at e
    exact e
  · simp [ractPresentation, PairPresentation.comp]
  · simp only [ractPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Functor.flip_obj_obj, Functor.flip_obj_map, Category.assoc, Category.id_comp]
    exact D.pentagon_ract n t t' t''

/-- Triangle for the units of the collage. -/
theorem triangle_assocR {x y : WithTop I} (h : x ≤ y) (X : B.Cell x y h)
    (Z : (T.catTop y).Obj) :
    (T.assocR h le_rfl X (B.unit y)).hom.app Z ≫
        ((T.actTop h).obj X).map ((T.actUnitor y).hom.app Z) =
      ((T.actTop h).map (B.ru h X).hom).app Z := by
  have e := NatTrans.congr_app (IsPresented.unique (T.productTop_universal y)
    (((T.isPresented_assocR h le_rfl X (B.unit y)).comp
      ((T.isPresented_actUnitor y).whiskerRight (T.actPresentation h X))).comp
      (isPresented_leftUnitor _))
    (T.isPresented_actMap h (B.ru h X).hom)
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · simp only [actPresentation, Functor.id_obj, PairPresentation.id, PairPresentation.comp,
      Functor.comp_obj, Category.assoc, NatTrans.comp_app, Functor.whiskerRight_app,
      Functor.leftUnitor_hom_app, Category.comp_id, Iso.app_hom] at e
    exact e
  · exact (Category.comp_id _).trans (B.triangle h le_top X V)
  · simp [actPresentation, PairPresentation.comp, PairPresentation.id]

/-- Triangle for the unit of the end. -/
theorem triangle_ractAssoc (x : WithTop I) (Z : (T.catTop x).Obj) (t : D.last.Obj) :
    (T.ractAssoc x D.unit t).hom.app Z ≫
        ((T.ractTop x).obj Z).map (D.mulLeftUnitor.hom.app t) =
      ((T.ractTop x).map ((T.ractUnitor x).hom.app Z)).app t := by
  have e := NatTrans.congr_app (IsPresented.unique (T.productTop_universal x)
    ((T.isPresented_ractAssoc x D.unit t).comp
      (T.isPresented_ractMap x (D.mulLeftUnitor.hom.app t)))
    (((T.isPresented_ractUnitor x).whiskerRight (T.ractPresentation x t)).comp
      (isPresented_leftUnitor _))
    (fun V ↦ ?_) fun n ↦ ?_) Z
  · simp only [ractPresentation, Functor.id_obj, PairPresentation.comp, Functor.comp_obj,
      Functor.flip_obj_obj, NatTrans.comp_app, Functor.flip_map_app, PairPresentation.id,
      Functor.whiskerRight_app, Functor.flip_obj_map, Functor.leftUnitor_hom_app,
      Category.comp_id] at e
    exact e
  · simp [ractPresentation, PairPresentation.comp, PairPresentation.id]
  · exact (D.triangle_ract n t).trans (Category.comp_id _).symm

end Tail

end BraidedDualizability.TensModel

end
