import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Comparison
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Existence
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Family
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.PrTensor.Presentation.Proofs.Model.Spine.Tail

/-!
# Existence of tails

Balanced Deligne–Kelly products of presentable module categories exist and have codes, and the
families of balanced functors given by the two actions extend to them, cocontinuously in both
variables. So every end datum has a tail.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {I : Type} [Preorder I]

attribute [local instance] Collage.lastMonoidal Collage.lastRightAction Collage.edgeAction

variable {B : Collage k (WithTop I)} {D : EndDatum B.lastPoint}

/-- A choice of coded balanced Deligne–Kelly products underlying a tail. -/
structure TailProducts (B : Collage k (WithTop I)) (D : EndDatum B.lastPoint) where
  /-- The category from a point to the end. -/
  cat : I → PrCode k
  /-- Composition through the last point. -/
  product : ∀ x : I, BalancedFunctor k B.Last (B.CellTop x) D.edge.Obj (cat x).Obj
  /-- Each product is a balanced Deligne–Kelly product. -/
  product_universal : ∀ x, (product x).IsBalancedDeligneKellyProduct

/-- Products through the last point exist, with codes as targets. -/
theorem nonempty_tailProducts : Nonempty (TailProducts B D) := by
  have : ∀ a : B.Last, PreservesColimitsOfSize.{u, u} (tensorLeft a) :=
    fun a ↦ (B.cocontinuous_left le_rfl le_rfl a).preservesColimits
  have : ∀ a : B.Last, PreservesColimitsOfSize.{u, u} (tensorRight a) :=
    fun a ↦ (B.cocontinuous_right le_rfl le_rfl a).preservesColimits
  have h : ∀ x : I, ∃ (A : PrCode k) (Φ : BalancedFunctor k B.Last (B.CellTop x) D.edge.Obj A.Obj),
      Φ.IsBalancedDeligneKellyProduct := fun x ↦ by
    have : ∀ c : B.Last,
        PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight (B.CellTop x) c) :=
      fun c ↦ (B.cocontinuous_right le_top le_rfl c).preservesColimits
    have : ∀ m : B.CellTop x,
        PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft B.Last m) :=
      fun m ↦ (B.cocontinuous_left le_top le_rfl m).preservesColimits
    have : ∀ c : B.Last,
        PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft D.edge.Obj c) :=
      fun c ↦ (D.act_left c).preservesColimits
    have : ∀ n : D.edge.Obj,
        PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionRight B.Last n) :=
      fun n ↦ (D.act_right n).preservesColimits
    obtain ⟨P, _, _, _, _, Φ, hΦ, -⟩ :=
      exists_isBalancedDeligneKellyProduct k B.Last (B.CellTop x) D.edge.Obj
    obtain ⟨A, e, he⟩ := PrCode.exists_equivalence k P
    have := he.additive
    have := he.linear
    have : PreservesColimitsOfSize.{u, u} e.inverse :=
      e.symm.toAdjunction.leftAdjoint_preservesColimits
    exact ⟨A, _, hΦ.postcompObj ⟨e.inverse, ⟨inferInstance, inferInstance, inferInstance⟩⟩⟩
  choose A Φ hΦ using h
  exact ⟨⟨A, Φ, hΦ⟩⟩

section Squares

universe v v'

variable {E : Type v'} [Category.{v} E] {a b c d e : E}

theorem tail_inv_square (p : a ≅ b) (q : b ≅ c) (r : c ≅ d) (s : a ≅ e) (u : e ≅ d)
    (h : p.hom ≫ q.hom ≫ r.hom = s.hom ≫ u.hom) :
    u.inv ≫ s.inv = r.inv ≫ q.inv ≫ p.inv := by
  have : p ≪≫ q ≪≫ r = s ≪≫ u := Iso.ext h
  simpa using (congrArg Iso.inv this).symm

theorem tail_middle_square (p : a ≅ b) (q : b ≅ c) (r : c ≅ d) (s : a ≅ e) (u : e ≅ d)
    (h : p.hom ≫ q.hom ≫ r.hom = s.hom ≫ u.hom) :
    s.inv ≫ p.hom = u.hom ≫ r.inv ≫ q.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h]
  simp

end Squares

namespace TailProducts

variable (T : TailProducts B D) {x y : I}

/-- The balancing of a product, typed by the composition of the collage and the action. -/
def bal (x : I) (V : B.CellTop x) (c : B.Last) (n : D.edge.Obj) :
    ((T.product x).toFunctor.obj (B.mul le_top le_rfl V c)).obj n ≅
      ((T.product x).toFunctor.obj V).obj ((D.act.obj c).obj n) :=
  (T.product x).balance V c n

theorem bal_left (x : I) {V V' : B.CellTop x} (f : V ⟶ V') (c : B.Last) (n : D.edge.Obj) :
    ((T.product x).toFunctor.map (B.mulRight le_top le_rfl f c)).app n ≫ (T.bal x V' c n).hom =
      (T.bal x V c n).hom ≫ ((T.product x).toFunctor.map f).app ((D.act.obj c).obj n) :=
  (T.product x).balance_naturality_left f c n

theorem bal_middle (x : I) (V : B.CellTop x) {c c' : B.Last} (g : c ⟶ c') (n : D.edge.Obj) :
    ((T.product x).toFunctor.map (B.mulLeft le_top le_rfl V g)).app n ≫ (T.bal x V c' n).hom =
      (T.bal x V c n).hom ≫ ((T.product x).toFunctor.obj V).map ((D.act.map g).app n) :=
  (T.product x).balance_naturality_middle V g n

theorem bal_right (x : I) (V : B.CellTop x) (c : B.Last) {n n' : D.edge.Obj} (e : n ⟶ n') :
    ((T.product x).toFunctor.obj (B.mul le_top le_rfl V c)).map e ≫ (T.bal x V c n').hom =
      (T.bal x V c n).hom ≫ ((T.product x).toFunctor.obj V).map ((D.act.obj c).map e) :=
  (T.product x).balance_naturality_right V c e

theorem bal_pentagon (x : I) (V : B.CellTop x) (c c' : B.Last) (n : D.edge.Obj) :
    (T.bal x V (B.mul le_rfl le_rfl c c') n).hom ≫
        ((T.product x).toFunctor.obj V).map (D.actAssoc c c' n).hom =
      ((T.product x).toFunctor.map (B.assoc le_top le_rfl le_rfl V c c').inv).app n ≫
        (T.bal x (B.mul le_top le_rfl V c) c' n).hom ≫
          (T.bal x V c ((D.act.obj c').obj n)).hom :=
  (T.product x).pentagon V c c' n

theorem bal_triangle (x : I) (V : B.CellTop x) (n : D.edge.Obj) :
    (T.bal x V (B.unit ⊤) n).hom ≫ ((T.product x).toFunctor.obj V).map (D.actUnitor.hom.app n) =
      ((T.product x).toFunctor.map (B.ru le_top V).hom).app n :=
  (T.product x).triangle V n

/-- The pairs carried to a product by composition with a category of the collage. -/
def actBalanced (h : (x : WithTop I) ≤ (y : WithTop I)) (X : B.Cell x y h) :
    BalancedFunctor k B.Last (B.CellTop y) D.edge.Obj (T.cat x).Obj where
  toFunctor := (B.comp h le_top).obj X ⋙ (T.product x).toFunctor
  rightExactLinear_left W := (T.product x).rightExactLinear_left (B.mul h le_top X W)
  rightExactLinear_right n :=
    ((B.cocontinuous_left h le_top X).isRightExactLinear k).comp
      ((T.product x).rightExactLinear_right n)
  balance W c n := ((T.product x).toFunctor.mapIso (B.assoc h le_top le_rfl X W c).symm).app n ≪≫
    T.bal x (B.mul h le_top X W) c n
  balance_naturality_left {W W'} f c n := by
    change ((T.product x).toFunctor.map
        (B.mulLeft h le_top X (B.mulRight le_top le_rfl f c))).app n ≫
        ((T.product x).toFunctor.map (B.assoc h le_top le_rfl X W' c).inv).app n ≫
          (T.bal x (B.mul h le_top X W') c n).hom =
      (((T.product x).toFunctor.map (B.assoc h le_top le_rfl X W c).inv).app n ≫
          (T.bal x (B.mul h le_top X W) c n).hom) ≫
        ((T.product x).toFunctor.map (B.mulLeft h le_top X f)).app ((D.act.obj c).obj n)
    rw [Category.assoc, ← T.bal_left x, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    refine congrArg (fun q ↦ ((T.product x).toFunctor.map q).app n ≫ _) ?_
    refine (Iso.eq_inv_comp _).mpr ?_
    refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mpr ?_)
    exact (B.assoc_naturality_middle h le_top le_rfl X f c).symm
  balance_naturality_middle W {c c'} g n := by
    change ((T.product x).toFunctor.map
        (B.mulLeft h le_top X (B.mulLeft le_top le_rfl W g))).app n ≫
        ((T.product x).toFunctor.map (B.assoc h le_top le_rfl X W c').inv).app n ≫
          (T.bal x (B.mul h le_top X W) c' n).hom =
      (((T.product x).toFunctor.map (B.assoc h le_top le_rfl X W c).inv).app n ≫
          (T.bal x (B.mul h le_top X W) c n).hom) ≫
        ((T.product x).toFunctor.obj (B.mul h le_top X W)).map ((D.act.map g).app n)
    rw [Category.assoc, ← T.bal_middle x, ← NatTrans.comp_app_assoc,
      ← Functor.map_comp, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    refine congrArg (fun q ↦ ((T.product x).toFunctor.map q).app n ≫ _) ?_
    refine (Iso.eq_inv_comp _).mpr ?_
    refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mpr ?_)
    exact (B.assoc_naturality_right h le_top le_rfl X W g).symm
  balance_naturality_right W c {n n'} e := by
    change ((T.product x).toFunctor.obj (B.mul h le_top X (B.mul le_top le_rfl W c))).map e ≫
        ((T.product x).toFunctor.map (B.assoc h le_top le_rfl X W c).inv).app n' ≫
          (T.bal x (B.mul h le_top X W) c n').hom =
      (((T.product x).toFunctor.map (B.assoc h le_top le_rfl X W c).inv).app n ≫
          (T.bal x (B.mul h le_top X W) c n).hom) ≫
        ((T.product x).toFunctor.obj (B.mul h le_top X W)).map ((D.act.obj c).map e)
    rw [Category.assoc, NatTrans.naturality_assoc, ← T.bal_right x]
  pentagon W c c' n := by
    let Φ := T.product x
    let V := B.mul h le_top X W
    let V' := B.mul h le_top X (B.mul le_top le_rfl W c)
    change ((Φ.toFunctor.map (B.assoc h le_top le_rfl X W (B.mul le_rfl le_rfl c c')).inv).app n ≫
          (T.bal x V (B.mul le_rfl le_rfl c c') n).hom) ≫
          (Φ.toFunctor.obj V).map (D.actAssoc c c' n).hom =
      (Φ.toFunctor.map
          (B.mulLeft h le_top X (B.assoc le_top le_rfl le_rfl W c c').inv)).app n ≫
        ((Φ.toFunctor.map (B.assoc h le_top le_rfl X (B.mul le_top le_rfl W c) c').inv).app n ≫
            (T.bal x V' c' n).hom) ≫
          (Φ.toFunctor.map (B.assoc h le_top le_rfl X W c).inv).app ((D.act.obj c').obj n) ≫
            (T.bal x V c ((D.act.obj c').obj n)).hom
    simp only [Category.assoc]
    rw [T.bal_pentagon, ← reassoc_of%
      (T.bal_left x (B.assoc h le_top le_rfl X W c).inv c' n)]
    simp only [Φ, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
    refine congrArg (fun q ↦ (Φ.toFunctor.map q).app n ≫ _) ?_
    change (B.assoc h le_top le_rfl X W (B.mul le_rfl le_rfl c c')).inv ≫
        (B.assoc le_top le_rfl le_rfl V c c').inv =
      B.mulLeft h le_top X (B.assoc le_top le_rfl le_rfl W c c').inv ≫
        (B.assoc h le_top le_rfl X (B.mul le_top le_rfl W c) c').inv ≫
          B.mulRight le_top le_rfl (B.assoc h le_top le_rfl X W c).inv c'
    refine tail_inv_square ((B.comp le_top le_rfl).mapIso (B.assoc h le_top le_rfl X W c) |>.app c')
      (B.assoc h le_top le_rfl X (B.mul le_top le_rfl W c) c')
      (((B.comp h le_top).obj X).mapIso (B.assoc le_top le_rfl le_rfl W c c'))
      (B.assoc (h.trans le_top) le_rfl le_rfl V c c')
      (B.assoc h le_top le_rfl X W (B.mul le_rfl le_rfl c c')) ?_
    exact B.pentagon h le_top le_rfl le_rfl X W c c'
  triangle W n := by
    change (((T.product x).toFunctor.map (B.assoc h le_top le_rfl X W (B.unit ⊤)).inv).app n ≫
          (T.bal x (B.mul h le_top X W) (B.unit ⊤) n).hom) ≫
        ((T.product x).toFunctor.obj (B.mul h le_top X W)).map (D.actUnitor.hom.app n) =
      ((T.product x).toFunctor.map (B.mulLeft h le_top X (B.ru le_top W).hom)).app n
    rw [Category.assoc, T.bal_triangle x, ← NatTrans.comp_app, ← Functor.map_comp]
    refine congrArg (fun q ↦ ((T.product x).toFunctor.map q).app n) ?_
    exact (Iso.inv_comp_eq _).mpr (B.assoc_ru h le_top X W).symm

/-- Composition with the categories of the collage, as a family. -/
def actFamily (h : (x : WithTop I) ≤ (y : WithTop I)) :
    B.Cell x y h ⥤ BalancedFunctor k B.Last (B.CellTop y) D.edge.Obj (T.cat x).Obj where
  obj := T.actBalanced h
  map {X X'} f :=
    { toNatTrans := Functor.whiskerRight ((B.comp h le_top).map f) (T.product x).toFunctor
      comm := fun W c n ↦ by
        change (((T.product x).toFunctor.map (B.assoc h le_top le_rfl X W c).inv).app n ≫
              (T.bal x _ c n).hom) ≫
            ((T.product x).toFunctor.map (B.mulRight h le_top f W)).app ((D.act.obj c).obj n) =
          ((T.product x).toFunctor.map (B.mulRight h le_top f (B.mul le_top le_rfl W c))).app n ≫
            ((T.product x).toFunctor.map (B.assoc h le_top le_rfl X' W c).inv).app n ≫
              (T.bal x _ c n).hom
        rw [Category.assoc, ← T.bal_left x, ← NatTrans.comp_app_assoc,
          ← Functor.map_comp, ← NatTrans.comp_app_assoc, ← Functor.map_comp]
        refine congrArg (fun q ↦ ((T.product x).toFunctor.map q).app n ≫ _) ?_
        refine (Iso.inv_comp_eq _).mpr ?_
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact (Iso.eq_comp_inv _).mpr (B.assoc_naturality_left h le_top le_rfl f W c) }
  map_id X := BalancedFunctor.hom_ext (by ext W n; change _ = 𝟙 _; simp; rfl)
  map_comp f g := BalancedFunctor.hom_ext (by
    ext W n
    change ((T.product x).toFunctor.map (((B.comp h le_top).map (f ≫ g)).app W)).app n =
      ((T.product x).toFunctor.map _).app n ≫ ((T.product x).toFunctor.map _).app n
    simp)

/-- The pairs carried to a product by composition with an object of the end. -/
def ractBalanced (x : I) (t : D.last.Obj) :
    BalancedFunctor k B.Last (B.CellTop x) D.edge.Obj (T.cat x).Obj where
  toFunctor := (T.product x).toFunctor ⋙
    (Functor.whiskeringLeft _ _ _).obj (D.ract.flip.obj t)
  rightExactLinear_left W :=
    ((D.ract_right t).isRightExactLinear k).comp ((T.product x).rightExactLinear_left W)
  rightExactLinear_right n := (T.product x).rightExactLinear_right ((D.ract.obj n).obj t)
  balance W c n := T.bal x W c ((D.ract.obj n).obj t) ≪≫
    ((T.product x).toFunctor.obj W).mapIso (D.middle c n t).symm
  balance_naturality_left {W W'} f c n := by
    change ((T.product x).toFunctor.map (B.mulRight le_top le_rfl f c)).app _ ≫
        (T.bal x W' c _).hom ≫
          ((T.product x).toFunctor.obj W').map (D.middle c n t).inv =
      ((T.bal x W c _).hom ≫
          ((T.product x).toFunctor.obj W).map (D.middle c n t).inv) ≫
        ((T.product x).toFunctor.map f).app _
    erw [reassoc_of% (T.bal_left x f c _), Category.assoc,
      ((T.product x).toFunctor.map f).naturality]
  balance_naturality_middle W {c c'} g n := by
    change ((T.product x).toFunctor.map (B.mulLeft le_top le_rfl W g)).app _ ≫
        (T.bal x W c' _).hom ≫
          ((T.product x).toFunctor.obj W).map (D.middle c' n t).inv =
      ((T.bal x W c _).hom ≫
          ((T.product x).toFunctor.obj W).map (D.middle c n t).inv) ≫
        ((T.product x).toFunctor.obj W).map ((D.ract.map ((D.act.map g).app n)).app t)
    erw [reassoc_of% (T.bal_middle x W g _), Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun q ↦ _ ≫ ((T.product x).toFunctor.obj W).map q) ?_
    refine (Iso.eq_inv_comp _).mpr ?_
    refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mpr ?_)
    exact (D.middle_left g n t).symm
  balance_naturality_right W c {n n'} e := by
    change ((T.product x).toFunctor.obj (B.mul le_top le_rfl W c)).map ((D.ract.map e).app t) ≫
        (T.bal x W c _).hom ≫
          ((T.product x).toFunctor.obj W).map (D.middle c n' t).inv =
      ((T.bal x W c _).hom ≫
          ((T.product x).toFunctor.obj W).map (D.middle c n t).inv) ≫
        ((T.product x).toFunctor.obj W).map ((D.ract.map ((D.act.obj c).map e)).app t)
    erw [reassoc_of% (T.bal_right x W c _), Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun q ↦ _ ≫ ((T.product x).toFunctor.obj W).map q) ?_
    refine (Iso.eq_inv_comp _).mpr ?_
    refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).mpr ?_)
    exact (D.middle_middle c e t).symm
  pentagon W c c' n := by
    let Φ := T.product x
    let N := (D.ract.obj n).obj t
    change ((T.bal x W (B.mul le_rfl le_rfl c c') N).hom ≫
          (Φ.toFunctor.obj W).map (D.middle (B.mul le_rfl le_rfl c c') n t).inv) ≫
        (Φ.toFunctor.obj W).map ((D.ract.map (D.actAssoc c c' n).hom).app t) =
      (Φ.toFunctor.map (B.assoc le_top le_rfl le_rfl W c c').inv).app N ≫
        ((T.bal x (B.mul le_top le_rfl W c) c' N).hom ≫
            (Φ.toFunctor.obj (B.mul le_top le_rfl W c)).map (D.middle c' n t).inv) ≫
          (T.bal x W c ((D.ract.obj ((D.act.obj c').obj n)).obj t)).hom ≫
            (Φ.toFunctor.obj W).map (D.middle c ((D.act.obj c').obj n) t).inv
    simp only [Category.assoc]
    erw [reassoc_of% (T.bal_right x W c (D.middle c' n t).inv),
      ← reassoc_of% (T.bal_pentagon x W c c' N), ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp]
    refine congrArg (fun q ↦ _ ≫ (Φ.toFunctor.obj W).map q) ?_
    exact tail_middle_square ((D.ract.mapIso (D.actAssoc c c' n)).app t)
      (D.middle c ((D.act.obj c').obj n) t) ((D.act.obj c).mapIso (D.middle c' n t))
      (D.middle (B.mul le_rfl le_rfl c c') n t) (D.actAssoc c c' N)
      (D.pentagon_actMiddle c c' n t)
  triangle W n := by
    change ((T.bal x W (B.unit ⊤) ((D.ract.obj n).obj t)).hom ≫
          ((T.product x).toFunctor.obj W).map (D.middle (B.unit ⊤) n t).inv) ≫
        ((T.product x).toFunctor.obj W).map ((D.ract.map (D.actUnitor.hom.app n)).app t) =
      ((T.product x).toFunctor.map (B.ru le_top W).hom).app ((D.ract.obj n).obj t)
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (T.bal_triangle x W ((D.ract.obj n).obj t))
    refine (CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
    refine (Iso.inv_comp_eq _).mpr ?_
    exact (D.middle_actUnitor n t).symm

/-- Composition with the end, as a family. -/
def ractFamily (x : I) :
    D.last.Obj ⥤ BalancedFunctor k B.Last (B.CellTop x) D.edge.Obj (T.cat x).Obj where
  obj := T.ractBalanced x
  map {t t'} e :=
    { toNatTrans := Functor.whiskerLeft (T.product x).toFunctor
        ((Functor.whiskeringLeft _ _ _).map (D.ract.flip.map e))
      comm := fun W c n ↦ by
        change ((T.bal x W c _).hom ≫ ((T.product x).toFunctor.obj W).map (D.middle c n t).inv) ≫
            ((T.product x).toFunctor.obj W).map ((D.ract.obj ((D.act.obj c).obj n)).map e) =
          ((T.product x).toFunctor.obj (B.mul le_top le_rfl W c)).map ((D.ract.obj n).map e) ≫
            (T.bal x W c _).hom ≫ ((T.product x).toFunctor.obj W).map (D.middle c n t').inv
        rw [reassoc_of% (T.bal_right x W c ((D.ract.obj n).map e)), Category.assoc,
          ← Functor.map_comp, ← Functor.map_comp]
        refine congrArg (fun q ↦ _ ≫ ((T.product x).toFunctor.obj W).map q) ?_
        refine (Iso.inv_comp_eq _).mpr ?_
        refine Eq.trans ?_ (Category.assoc _ _ _)
        exact (Iso.eq_comp_inv _).mpr (D.middle_right c n e) }
  map_id t := BalancedFunctor.hom_ext (by
    ext W n
    change ((T.product x).toFunctor.obj W).map ((D.ract.obj n).map (𝟙 t)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id])
  map_comp e e' := BalancedFunctor.hom_ext (by
    ext W n
    change ((T.product x).toFunctor.obj W).map ((D.ract.obj n).map (e ≫ e')) =
      ((T.product x).toFunctor.obj W).map _ ≫ ((T.product x).toFunctor.obj W).map _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl)

/-- The pairs carried to a product by composition with the collage, as a family of cocontinuous
balanced functors. -/
def actCocontinuousFamily (h : (x : WithTop I) ≤ (y : WithTop I)) :
    B.Cell x y h ⥤
      CocontinuousBalancedFunctor k B.Last (B.CellTop y) D.edge.Obj (T.cat x).Obj :=
  ObjectProperty.lift _ (T.actFamily h) fun X ↦
    ⟨fun W ↦ (T.product_universal x).isCocontinuousBilinear.cocontinuousLinear_left
        (B.mul h le_top X W),
      fun n ↦ (B.cocontinuous_left h le_top X).comp
        ((T.product_universal x).isCocontinuousBilinear.cocontinuousLinear_right n)⟩

/-- The pairs carried to a product by composition with the end, as a family of cocontinuous
balanced functors. -/
def ractCocontinuousFamily (x : I) :
    D.last.Obj ⥤ CocontinuousBalancedFunctor k B.Last (B.CellTop x) D.edge.Obj (T.cat x).Obj :=
  ObjectProperty.lift _ (T.ractFamily x) fun t ↦
    ⟨fun W ↦ (D.ract_right t).comp
        ((T.product_universal x).isCocontinuousBilinear.cocontinuousLinear_left W),
      fun n ↦ (T.product_universal x).isCocontinuousBilinear.cocontinuousLinear_right
        ((D.ract.obj n).obj t)⟩

/-- The tail obtained by extending both actions to the chosen products. -/
def tail : Tail B D where
  cat := T.cat
  product := T.product
  product_universal := T.product_universal
  act {_ y} h := (T.product_universal y).liftFamily (T.actCocontinuousFamily h)
  act_left {_ y} h :=
    (T.product_universal y).isCocontinuousLinear_liftFamily_obj (T.actCocontinuousFamily h)
  act_right {x y} h :=
    (T.product_universal y).isCocontinuousLinear_liftFamily_flip (T.actCocontinuousFamily h)
    (fun W n ↦ (B.comp h le_top).flip.obj W ⋙ (T.product x).toFunctor.flip.obj n)
    (fun W n ↦ (B.cocontinuous_right h le_top W).comp
      ((T.product_universal x).isCocontinuousBilinear.cocontinuousLinear_right n))
    ((T.product_universal y).liftFamilyIso (T.actCocontinuousFamily h))
    (fun f W n ↦
      (T.product_universal y).liftFamilyIso_naturality_param (T.actCocontinuousFamily h) f W n)
  ract x := ((T.product_universal x).liftFamily (T.ractCocontinuousFamily x)).flip
  ract_left x :=
    (T.product_universal x).isCocontinuousLinear_liftFamily_flip (T.ractCocontinuousFamily x)
    (fun W n ↦ D.ract.obj n ⋙ (T.product x).toFunctor.obj W)
    (fun W n ↦ (D.ract_left n).comp
      ((T.product_universal x).isCocontinuousBilinear.cocontinuousLinear_left W))
    ((T.product_universal x).liftFamilyIso (T.ractCocontinuousFamily x))
    (fun f W n ↦
      (T.product_universal x).liftFamilyIso_naturality_param (T.ractCocontinuousFamily x) f W n)
  ract_right x :=
    (T.product_universal x).isCocontinuousLinear_liftFamily_obj (T.ractCocontinuousFamily x)
  actIso {_ y} h X W n := (T.product_universal y).liftFamilyIso (T.actCocontinuousFamily h) X W n
  actIso_param {_ y} h _ _ f W n :=
    (T.product_universal y).liftFamilyIso_naturality_param (T.actCocontinuousFamily h) f W n
  actIso_left {_ y} h X _ _ g n :=
    (T.product_universal y).liftFamilyIso_naturality_left (T.actCocontinuousFamily h) X g n
  actIso_right {_ y} h X W _ _ e :=
    (T.product_universal y).liftFamilyIso_naturality_right (T.actCocontinuousFamily h) X W e
  actIso_balance {_ y} h X W c n :=
    (T.product_universal y).liftFamilyIso_balance (T.actCocontinuousFamily h) X W c n
  ractIso x W n t := (T.product_universal x).liftFamilyIso (T.ractCocontinuousFamily x) t W n
  ractIso_param x W n _ _ e :=
    (T.product_universal x).liftFamilyIso_naturality_param (T.ractCocontinuousFamily x) e W n
  ractIso_left x _ _ g n t :=
    (T.product_universal x).liftFamilyIso_naturality_left (T.ractCocontinuousFamily x) t g n
  ractIso_right x W _ _ e t :=
    (T.product_universal x).liftFamilyIso_naturality_right (T.ractCocontinuousFamily x) t W e
  ractIso_balance x W c n t :=
    (T.product_universal x).liftFamilyIso_balance (T.ractCocontinuousFamily x) t W c n

end TailProducts

/-- Every end datum has a tail. -/
theorem nonempty_tail : Nonempty (Tail B D) :=
  ⟨nonempty_tailProducts.some.tail⟩

end BraidedDualizability.TensModel

end
