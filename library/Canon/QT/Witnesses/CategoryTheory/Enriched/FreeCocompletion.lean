import Canon.CategoryTheory.Enriched.FreeCocompletion
import Canon.CategoryTheory.Enriched.FunctorCategory.Sanity
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

universe w u v

open CategoryTheory MonoidalCategory BraidedCategory Opposite MonoidalOpposite

attribute [local instance] MonoidalClosed.enrichedCategorySelf

namespace QT.Witnesses.CategoryTheory.Enriched.FreeCocompletion

theorem tExt {X Y : Type w} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext (FC := TypeCat.Fun) f g h

section SSet

open SimplicialCategory

attribute [local instance high] FunctorToTypes.monoidalClosed

theorem sHomExt {A X Y : SSet.{v}} {f g : A ⟶ X.functorHom Y}
    (h : ∀ n a m φ x, ((f.app n a).app m φ) x = ((g.app n a).app m φ) x) : f = g := by
  refine NatTrans.ext (funext fun n => ?_)
  exact tExt fun a => Functor.functorHom_ext fun m φ => tExt fun x => h n a m φ x

def tensorHomSSet (X X' Y Y' : SSet.{v}) :
    X.functorHom X' ⊗ Y.functorHom Y' ⟶ (X ⊗ Y).functorHom (X' ⊗ Y') where
  app _ := ↾fun p =>
    { app := fun m f => ↾fun q => (show (X' ⊗ Y').obj m from (p.1.app m f q.1, p.2.app m f q.2))
      naturality := fun h f => tExt fun q => Prod.ext
        (types_congr_hom (p.1.naturality h f) q.1) (types_congr_hom (p.2.naturality h f) q.2) }
  naturality _ _ _ := tExt fun _ => Functor.functorHom_ext fun _ _ => rfl

def weaklyCompatibleMonoidalSSet : WeaklyCompatibleMonoidal SSet.{v} where
  tensorHom := tensorHomSSet
  eHomEquiv_tensorHom _ _ := sHomExt fun _ _ _ _ _ => rfl
  tensorHom_comp _ _ _ _ _ _ := sHomExt fun _ _ _ _ _ => rfl
  associator_naturality _ _ _ _ _ _ := sHomExt fun _ _ _ _ _ => rfl
  leftUnitor_naturality _ _ := sHomExt fun _ _ _ _ _ => rfl
  rightUnitor_naturality _ _ := sHomExt fun _ _ _ _ _ => rfl

def weaklyCompatibleSymmetricSSet : WeaklyCompatibleSymmetric SSet.{v} where
  toWeaklyCompatibleMonoidal := weaklyCompatibleMonoidalSSet
  braiding_naturality _ _ _ _ := sHomExt fun _ _ _ _ _ => rfl

def tensorRightAdjSSet (Y : SSet.{v}) : tensorRight Y ⊣ ihom Y :=
  (ihom.adjunction Y).ofNatIsoLeft (tensorLeftIsoTensorRight Y)

instance monoidalClosedSSetMop : MonoidalClosed SSet.{v}ᴹᵒᵖ where
  closed Y :=
    { rightAdj := (unmopFunctor _ ⋙ ihom (unmop Y)) ⋙ mopFunctor _
      adj := (mopEquiv SSet.{v}).symm.toAdjunction.comp
        ((tensorRightAdjSSet (unmop Y)).comp (mopEquiv SSet.{v}).toAdjunction) }

def curryRightSSet (X Y Z : SSet.{v}) : (Y ⊗ Z).functorHom X ⟶ Z.functorHom (Y.functorHom X) where
  app n := ↾fun τ =>
    { app := fun m f => ↾fun z =>
        { app := fun k g => ↾fun y => τ.app k (f ≫ g) (show (Y ⊗ Z).obj k from (y, Z.map g z))
          naturality := fun {k k'} h g => tExt fun y => by
            refine Eq.trans ?_ (types_congr_hom (τ.naturality h (f ≫ g))
              (show (Y ⊗ Z).obj k from (y, Z.map g z)))
            exact congrArg₂ (fun a b => τ.app k' a (show (Y ⊗ Z).obj k' from (Y.map h y, b)))
              (Category.assoc f g h).symm (Functor.map_comp_apply Z g h z) }
      naturality := fun {m m'} h f => tExt fun z => Functor.functorHom_ext fun k g =>
        tExt fun y => congrArg₂ (fun a b => τ.app k a (show (Y ⊗ Z).obj k from (y, b)))
          (Category.assoc f h g) (Functor.map_comp_apply Z h g z).symm }
  naturality n n' e := tExt fun τ => Functor.functorHom_ext fun m f => tExt fun z =>
    Functor.functorHom_ext fun k g => tExt fun y =>
      congrArg (fun a => τ.app k a (show (Y ⊗ Z).obj k from (y, Z.map g z)))
        (Category.assoc e f g).symm

def curryLeftSSet (X Y Z : SSet.{v}) : (Z ⊗ Y).functorHom X ⟶ Z.functorHom (Y.functorHom X) where
  app n := ↾fun τ =>
    { app := fun m f => ↾fun z =>
        { app := fun k g => ↾fun y => τ.app k (f ≫ g) (show (Z ⊗ Y).obj k from (Z.map g z, y))
          naturality := fun {k k'} h g => tExt fun y => by
            refine Eq.trans ?_ (types_congr_hom (τ.naturality h (f ≫ g))
              (show (Z ⊗ Y).obj k from (Z.map g z, y)))
            exact congrArg₂ (fun a b => τ.app k' a (show (Z ⊗ Y).obj k' from (b, Y.map h y)))
              (Category.assoc f g h).symm (Functor.map_comp_apply Z g h z) }
      naturality := fun {m m'} h f => tExt fun z => Functor.functorHom_ext fun k g =>
        tExt fun y => congrArg₂ (fun a b => τ.app k a (show (Z ⊗ Y).obj k from (b, y)))
          (Category.assoc f h g) (Functor.map_comp_apply Z h g z).symm }
  naturality n n' e := tExt fun τ => Functor.functorHom_ext fun m f => tExt fun z =>
    Functor.functorHom_ext fun k g => tExt fun y =>
      congrArg (fun a => τ.app k a (show (Z ⊗ Y).obj k from (Z.map g z, y)))
        (Category.assoc e f g).symm

theorem sHomExt₂ {A X Y Z : SSet.{v}} {f g : A ⟶ Z.functorHom (Y.functorHom X)}
    (h : ∀ n a m φ z k ψ y,
      (((f.app n a).app m φ z).app k ψ) y = (((g.app n a).app m φ z).app k ψ) y) :
    f = g :=
  sHomExt fun n a m φ z => Functor.functorHom_ext fun k ψ => tExt fun y => h n a m φ z k ψ y

theorem eval_restrict {X Y Z : SSet.{v}} {n m k : SimplexCategoryᵒᵖ}
    (σ : (Z.functorHom (Y.functorHom X)).obj n) (f : n ⟶ m) (g : m ⟶ k) (z : Z.obj m)
    (y : Y.obj k) :
    ((σ.app k (f ≫ g) (Z.map g z)).app k (𝟙 k)) y = ((σ.app m f z).app k g) y :=
  (congrArg (fun t : (Y.functorHom X).obj k => (t.app k (𝟙 k)) y)
    (types_congr_hom (σ.naturality g f) z)).trans
    (congrArg (fun a => ((σ.app m f z).app k a) y) (Category.comp_id g))

def compatibleClosedMonoidalSSet : CompatibleClosedMonoidal SSet.{v} where
  toWeaklyCompatibleMonoidal := weaklyCompatibleMonoidalSSet
  isIso_evRight X Y Z := ⟨curryRightSSet X Y Z,
    sHomExt₂ fun _ σ _ f z _ g y => eval_restrict σ f g z y,
    sHomExt fun _ τ m f q => congrArg₂ (fun a b => τ.app m a (show (Y ⊗ Z).obj m from (q.1, b)))
      (Category.comp_id f) (Functor.map_id_apply Z _ q.2)⟩
  isIso_evLeft X Y Z := ⟨curryLeftSSet X Y Z,
    sHomExt₂ fun _ σ _ f z _ g y => eval_restrict σ f g z y,
    sHomExt fun _ τ m f q => congrArg₂ (fun a b => τ.app m a (show (Z ⊗ Y).obj m from (b, q.2)))
      (Category.comp_id f) (Functor.map_id_apply Z _ q.1)⟩

def compatibleClosedSymmetricSSet : CompatibleClosedSymmetric SSet.{v} where
  toWeaklyCompatibleSymmetric := weaklyCompatibleSymmetricSSet
  isIso_evRight := compatibleClosedMonoidalSSet.isIso_evRight
  isIso_evLeft := compatibleClosedMonoidalSSet.isIso_evLeft

def sSetCompatibleClosedSymmetric : CompatibleClosedSymmetric SSet.{v} :=
  compatibleClosedSymmetricSSet

end SSet

end QT.Witnesses.CategoryTheory.Enriched.FreeCocompletion
