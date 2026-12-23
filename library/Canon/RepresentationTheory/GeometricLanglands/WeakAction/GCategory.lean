import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.Published3.ModuleCategory.FunctorCategory
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra
import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

universe u

noncomputable section
open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.AffineGroupScheme

/-- A categorical representation, or `G`-category, of an affine group scheme `G = Spec A` over a
field `k`: a module category over the quasi-coherent sheaves on `G` with convolution. These sheaves
are the `A`-modules; the convolution of `M` and `N` is `M ⊗ N` over `k`, on which `A` acts through
its comultiplication. A point of `G` acts by its skyscraper sheaf.

The categories are locally presentable and `k`-linear, and the action is linear and preserves
colimits in each variable. They are ordinary categories, in place of the dg categories of the
source.
See more: ben-zvi-sakellaridis-venkatesh-relative, §6.3.5, unnumbered.
Catalogue: rt-def-categorical-representation-algebraic-group. -/
structure GCategory (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A] where
  /-- The underlying category. -/
  toPr : Pr.{u, u, u + 1} k
  /-- The action of the sheaves on `G`. -/
  [action : MonoidalLeftAction (BialgebraRep k A) toPr]
  [isLeftModuleCategory : Pr.IsLeftModuleCategory k (BialgebraRep.toPr A k) toPr]

/-- A `𝔾ₘ`-category: a `G`-category for `𝔾ₘ = Spec k[T, T⁻¹]`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §6.3.5, unnumbered.
Catalogue: rt-def-gm-category-correspondence-graded-categories. -/
abbrev GmCategory (k : Type u) [Field k] : Type _ := GCategory k (LaurentPolynomial k)

namespace GCategory

open MonoidalLeftAction Functor.OplaxLeftLinear

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A `G`-category stands for its type of objects.
See more: ben-zvi-sakellaridis-venkatesh-relative, §6.3.5, unnumbered.
Catalogue: rt-def-categorical-representation-algebraic-group. -/
instance coeSort : CoeSort (GCategory k A) (Type (u + 1)) := ⟨fun C => C.toPr⟩

/-- The action of the sheaves on `G` on a `G`-category.
See more: ben-zvi-sakellaridis-venkatesh-relative, §6.3.5, unnumbered.
Catalogue: rt-def-categorical-representation-algebraic-group. -/
instance leftAction (C : GCategory k A) : MonoidalLeftAction (BialgebraRep k A) C := C.action

/-- Two transformations of functors of `G`-categories are equal if their components are.
See more: ben-zvi-sakellaridis-venkatesh-relative, §6.3.5, unnumbered.
Catalogue: rt-def-categorical-representation-algebraic-group. -/
theorem hom_ext {C D : GCategory k A}
    {F G : Published3.CocontinuousModuleFunctor k (BialgebraRep k A) C D}
    {η θ : F ⟶ G} (h : ∀ m, η.hom.natTrans.app m = θ.hom.natTrans.app m) : η = θ :=
  ObjectProperty.hom_ext _ (ModuleFunctor.hom_ext (NatTrans.ext (funext h)))

/-- `Cat_G`: the `G`-categories, the linear functors that preserve colimits and commute with the
actions, and the natural transformations that commute with the actions.
See more: ben-zvi-sakellaridis-venkatesh-relative, §6.3.5, unnumbered.
Catalogue: rt-def-categorical-representation-algebraic-group. -/
instance bicategory : Bicategory (GCategory k A) where
  Hom C D := Published3.CocontinuousModuleFunctor k (BialgebraRep k A) C D
  id C := ⟨⟨𝟭 C⟩, ⟨inferInstance, inferInstance, inferInstance⟩⟩
  comp F G := ⟨⟨F.obj.toFunctor ⋙ G.obj.toFunctor⟩, by
    obtain ⟨_, _, _⟩ := F.property
    obtain ⟨_, _, _⟩ := G.property
    exact ⟨inferInstance, inferInstance, inferInstance⟩⟩
  homCategory _ _ := inferInstance
  whiskerLeft F G H t := ObjectProperty.homMk
    ⟨Functor.whiskerLeft F.obj.toFunctor t.hom.natTrans, fun c m => by
      change t.hom.natTrans.app _ ≫ H.obj.toFunctor.map (δₗ F.obj.toFunctor c m) ≫
          δₗ H.obj.toFunctor c _ =
        (G.obj.toFunctor.map (δₗ F.obj.toFunctor c m) ≫ δₗ G.obj.toFunctor c _) ≫
          c ⊴ₗ t.hom.natTrans.app _
      rw [Category.assoc, ← t.hom.comm, NatTrans.naturality_assoc]⟩
  whiskerRight := fun {C D E F G} t H => ObjectProperty.homMk
    ⟨Functor.whiskerRight t.hom.natTrans H.obj.toFunctor, fun c m => by
      change H.obj.toFunctor.map (t.hom.natTrans.app _) ≫
          H.obj.toFunctor.map (δₗ G.obj.toFunctor c m) ≫ δₗ H.obj.toFunctor c _ =
        (H.obj.toFunctor.map (δₗ F.obj.toFunctor c m) ≫ δₗ H.obj.toFunctor c _) ≫
          c ⊴ₗ H.obj.toFunctor.map (t.hom.natTrans.app m)
      rw [← H.obj.toFunctor.map_comp_assoc, t.hom.comm, H.obj.toFunctor.map_comp_assoc,
        δₗ_naturality_right, Category.assoc]⟩
  associator F G H := ObjectProperty.isoMk _ <|
    ModuleFunctor.isoMk (Functor.associator _ _ _) fun c m => by
      change 𝟙 _ ≫ H.obj.toFunctor.map (G.obj.toFunctor.map (δₗ F.obj.toFunctor c m)) ≫
          H.obj.toFunctor.map (δₗ G.obj.toFunctor c _) ≫ δₗ H.obj.toFunctor c _ =
        (H.obj.toFunctor.map (G.obj.toFunctor.map (δₗ F.obj.toFunctor c m) ≫
          δₗ G.obj.toFunctor c _) ≫ δₗ H.obj.toFunctor c _) ≫ c ⊴ₗ 𝟙 _
      simp only [Category.id_comp, Functor.map_comp, Category.assoc, actionHomRight_id,
        Category.comp_id]
  leftUnitor F := ObjectProperty.isoMk _ <|
    ModuleFunctor.isoMk (Functor.leftUnitor _) fun c m => by
      change 𝟙 _ ≫ δₗ F.obj.toFunctor c m =
        (F.obj.toFunctor.map (𝟙 _) ≫ δₗ F.obj.toFunctor c m) ≫ c ⊴ₗ 𝟙 _
      simp only [Category.id_comp, CategoryTheory.Functor.map_id, actionHomRight_id,
        Category.comp_id]
  rightUnitor F := ObjectProperty.isoMk _ <|
    ModuleFunctor.isoMk (Functor.rightUnitor _) fun c m => by
      change 𝟙 _ ≫ δₗ F.obj.toFunctor c m = (δₗ F.obj.toFunctor c m ≫ 𝟙 _) ≫ c ⊴ₗ 𝟙 _
      simp only [Category.id_comp, Category.comp_id, actionHomRight_id]
  whiskerLeft_id F G := hom_ext fun m => rfl
  whiskerLeft_comp F _ _ _ η θ := hom_ext fun m => rfl
  id_whiskerLeft η := hom_ext fun m => by
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  comp_whiskerLeft F G _ _ η := hom_ext fun m => by
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  id_whiskerRight F G := hom_ext fun m => G.obj.toFunctor.map_id _
  comp_whiskerRight η θ H := hom_ext fun m => H.obj.toFunctor.map_comp _ _
  whiskerRight_id η := hom_ext fun m => by
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_comp η G H := hom_ext fun m => by
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  whisker_assoc F _ _ η H := hom_ext fun m => by
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  whisker_exchange η θ := hom_ext fun m => (θ.hom.natTrans.naturality _).symm
  pentagon F G H I := hom_ext fun m => by
    let x := H.obj.toFunctor.obj (G.obj.toFunctor.obj (F.obj.toFunctor.obj m))
    have h : I.obj.toFunctor.map (𝟙 x) ≫ 𝟙 (I.obj.toFunctor.obj x) ≫ 𝟙 (I.obj.toFunctor.obj x) =
        𝟙 (I.obj.toFunctor.obj x) ≫ 𝟙 (I.obj.toFunctor.obj x) := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact h
  triangle F G := hom_ext fun m => by
    let x := F.obj.toFunctor.obj m
    have h : 𝟙 (G.obj.toFunctor.obj x) ≫ 𝟙 (G.obj.toFunctor.obj x) =
        G.obj.toFunctor.map (𝟙 x) := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact h

end GCategory

end AlgebraicGeometry.AffineGroupScheme
