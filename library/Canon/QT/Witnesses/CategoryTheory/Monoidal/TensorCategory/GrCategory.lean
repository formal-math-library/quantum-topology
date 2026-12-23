import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Mathlib.CategoryTheory.Monoidal.Discrete


namespace QT.Witnesses.CategoryTheory.Monoidal.TensorCategory.GrCategory

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory

section Discrete

variable (G : Type) [Group G] (X : Type) [MulAction G X]

instance subsingleton_hom (F F' : Autoequivalences (Discrete X)) : Subsingleton (F ⟶ F') :=
  ⟨fun _ _ => Core.hom_ext (ObjectProperty.hom_ext _
    (MonoidalOpposite.hom_ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))))⟩

def translate (g : G) : Autoequivalences (Discrete X) :=
  ⟨⟨MonoidalOpposite.mop (Discrete.equivalence (MulAction.toPerm g : X ≃ X)).functor,
    inferInstanceAs (Discrete.equivalence (MulAction.toPerm g : X ≃ X)).functor.IsEquivalence⟩⟩

def isoOfObj {F F' : Autoequivalences (Discrete X)}
    (h : ∀ x, (MonoidalOpposite.unmop F.of.obj).obj x = (MonoidalOpposite.unmop F'.of.obj).obj x) :
    F ≅ F' :=
  Core.isoMk (ObjectProperty.isoMk _ ((mopFunctor _).mapIso
    (NatIso.ofComponents (fun x => eqToIso (h x)) (fun _ => Subsingleton.elim _ _))))

def translateCoreMonoidal : (Discrete.functor (translate G X)).CoreMonoidal where
  εIso := isoOfObj X fun x => Discrete.ext (one_smul G x.as).symm
  μIso g h := isoOfObj X fun x => Discrete.ext (mul_smul g.as h.as x.as).symm
  μIso_hom_natural_left _ _ := Subsingleton.elim _ _
  μIso_hom_natural_right _ _ := Subsingleton.elim _ _
  associativity _ _ _ := Subsingleton.elim _ _
  left_unitality _ := Subsingleton.elim _ _
  right_unitality _ := Subsingleton.elim _ _

def translationAction : CategoryAction G (Discrete X) where
  functor := Discrete.functor (translate G X)
  monoidal := (translateCoreMonoidal G X).toMonoidal

end Discrete

section DiscreteMonoidal

variable (G : Type) [Group G] (M : Type) [CommMonoid M] [MulDistribMulAction G M]

def autFun (g : G) : LaxMonoidalFunctor (Discrete M) (Discrete M) :=
  LaxMonoidalFunctor.of (Discrete.monoidalFunctor (MulDistribMulAction.toMonoidHom M g))

def lmIso {F F' : LaxMonoidalFunctor (Discrete M) (Discrete M)}
    (h : ∀ x, F.obj x = F'.obj x) : F ≅ F' :=
  LaxMonoidalFunctor.isoOfComponents (fun x => eqToIso (h x)) (fun _ => Subsingleton.elim _ _)
    (Subsingleton.elim _ _) (fun _ _ => Subsingleton.elim _ _)

theorem autFun_isStrong (g : G) : LaxMonoidalFunctor.isStrong (Discrete M) (autFun G M g) :=
  ⟨inferInstance, fun _ _ => inferInstance⟩

theorem autFun_skeleton_mul {g h : G} (hgh : g * h = 1) :
    toSkeleton (⟨autFun G M g, autFun_isStrong G M g⟩ :
      (LaxMonoidalFunctor.isStrong (Discrete M)).FullSubcategory) *
    toSkeleton ⟨autFun G M h, autFun_isStrong G M h⟩ = 1 := by
  rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
  exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _
    (lmIso M fun x => Discrete.ext (by
      change g • h • x.as = x.as
      rw [← mul_smul, hgh, one_smul])))

theorem autFun_isTensorAutoequivalence (g : G) :
    LaxMonoidalFunctor.isTensorAutoequivalence (Discrete M) (autFun G M g) :=
  ⟨autFun_isStrong G M g, isUnit_iff_exists.2 ⟨_,
    autFun_skeleton_mul G M (mul_inv_cancel g), autFun_skeleton_mul G M (inv_mul_cancel g)⟩⟩

instance subsingleton_tensorAut_hom (F F' : MonoidalAutGroupoid (Discrete M)) :
    Subsingleton (F ⟶ F') :=
  ⟨fun _ _ => Core.hom_ext (ObjectProperty.hom_ext _ (LaxMonoidalFunctor.hom_ext
    (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))))⟩

def tensorAut (g : G) : MonoidalAutGroupoid (Discrete M) :=
  ⟨⟨autFun G M g, autFun_isTensorAutoequivalence G M g⟩⟩

def tensorAutCoreMonoidal : (Discrete.functor (tensorAut G M)).CoreMonoidal where
  εIso := Core.isoMk (ObjectProperty.isoMk _
    (lmIso M fun x => Discrete.ext (one_smul G x.as).symm))
  μIso g h := Core.isoMk (ObjectProperty.isoMk _
    (lmIso M fun x => Discrete.ext (mul_smul g.as h.as x.as).symm))
  μIso_hom_natural_left _ _ := Subsingleton.elim _ _
  μIso_hom_natural_right _ _ := Subsingleton.elim _ _
  associativity _ _ _ := Subsingleton.elim _ _
  left_unitality _ := Subsingleton.elim _ _
  right_unitality _ := Subsingleton.elim _ _

def autAction : MonoidalCategoryAction G (Discrete M) where
  functor := Discrete.functor (tensorAut G M)
  monoidal := (tensorAutCoreMonoidal G M).toMonoidal

end DiscreteMonoidal

section Models

def permAction : CategoryAction (Equiv.Perm (Fin 3)) (Discrete (Fin 3)) :=
  translationAction _ _

theorem permAction_swap :
    (MonoidalOpposite.unmop (permAction.functor.obj ⟨Equiv.swap 0 1⟩).of.obj).obj ⟨0⟩ = ⟨1⟩ :=
  rfl

abbrev Z3 : Type := Multiplicative (ZMod 3)

def mulAutAction : MonoidalCategoryAction (MulAut Z3) (Discrete Z3) :=
  autAction _ _

theorem mulAutAction_inv :
    ((mulAutAction.functor.obj ⟨MulEquiv.inv _⟩).of.obj.obj ⟨.ofAdd 1⟩).as = .ofAdd 2 :=
  rfl

end Models

end QT.Witnesses.CategoryTheory.Monoidal.TensorCategory.GrCategory
