import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
import Mathlib.CategoryTheory.MorphismProperty.IsSmall

/-!
# Presentations of presentable infinity-categories

A presentation consists of a small category and a small set of maps between diagrams of simplicial
sets of this shape. It presents the infinity-category of the diagrams of spaces in which these maps
have been made invertible. Every presentable infinity-category arises in this way.

## Main definitions

* `Published3.SmallPresentation`: a presentation.
* `Published3.SmallPresentation.HasInternalHomsOver P c`: the slice over `c` of the
  infinity-category presented by `P` has internal homs.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

noncomputable section

namespace Published3

/-- A **presentation** of a presentable infinity-category: a small category and a small set of maps
between simplicial diagrams of this shape. The infinity-category is the localization of the diagrams
at these maps. Its objects are the local diagrams, `SimplicialPresheaf.IsLocal`: the injectively
fibrant diagrams `Z` for which each of the maps `A ⟶ B` gives a weak equivalence from the simplicial
set of maps `B ⟶ Z` to that of maps `A ⟶ Z`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.439.
See more: Dugger, Combinatorial model categories have presentations, arXiv:math/0007068, §1 (definition
before Theorem 1.1); Barwick, On (enriched) left Bousfield localizations of model categories,
arXiv:0708.2067, Definition 2.33
See more: schommer-pries-dualizability-low-dimensional p.59
Convention: the diagrams are covariant functors on `shape`, so that `shape` is the opposite of the category that is usually embedded. -/
structure SmallPresentation : Type (u + 1) where
  /-- The shape of the diagrams. -/
  shape : Type u
  [category : SmallCategory shape]
  /-- The maps that become equivalences. -/
  maps : MorphismProperty (shape ⥤ SSet.{u})
  /-- They form a small set. -/
  isSmall : MorphismProperty.IsSmall.{u} maps

instance (P : SmallPresentation.{u}) : SmallCategory P.shape :=
  P.category

attribute [local instance] Over.cartesianMonoidalCategory

section Over

variable {J : Type u} [SmallCategory J] {c : J ⥤ SSet.{u}}

/-- The product of a diagram `W` over `c` with a simplicial set `K`, as a diagram over `c`. -/
def cylinderOver (W : Over c) (K : SSet.{u}) : Over c :=
  Over.mk (fst W.left ((Functor.const J).obj K) ≫ W.hom)

/-- The product of a map over `c` and a map of simplicial sets. -/
def cylinderOver.map {W W' : Over c} {K K' : SSet.{u}} (f : W ⟶ W') (g : K ⟶ K') :
    cylinderOver W K ⟶ cylinderOver W' K' :=
  Over.homMk (f.left ⊗ₘ (Functor.const J).map g) (by simp [cylinderOver])

/-- The projection of the product with a simplicial set. -/
def cylinderOver.proj (W : Over c) (K : SSet.{u}) : cylinderOver W K ⟶ W :=
  Over.homMk (fst _ _)

theorem cylinderOver.map_id (W : Over c) {K : SSet.{u}} {g : K ⟶ K} (hg : g = 𝟙 K) :
    map (𝟙 W) g = 𝟙 _ := by
  subst hg
  refine Over.OverMorphism.ext ?_
  change 𝟙 W.left ⊗ₘ (Functor.const J).map (𝟙 K) = 𝟙 _
  simp

theorem cylinderOver.map_map {W W' W'' : Over c} {K K' K'' : SSet.{u}} (f : W ⟶ W') (g : K ⟶ K')
    (f' : W' ⟶ W'') (g' : K' ⟶ K'') : map f g ≫ map f' g' = map (f ≫ f') (g ≫ g') := by
  refine Over.OverMorphism.ext ?_
  change (f.left ⊗ₘ (Functor.const J).map g) ≫ (f'.left ⊗ₘ (Functor.const J).map g') =
    (f.left ≫ f'.left) ⊗ₘ (Functor.const J).map (g ≫ g')
  simp

theorem cylinderOver.map_proj {W W' : Over c} {K K' : SSet.{u}} (f : W ⟶ W') (g : K ⟶ K') :
    map f g ≫ proj W' K' = proj W K ≫ f := by
  refine Over.OverMorphism.ext ?_
  change (f.left ⊗ₘ (Functor.const J).map g) ≫ fst _ _ = fst _ _ ≫ f.left
  simp

/-- The simplicial set of the maps over `c` from `W` to `Y`: its `n`-simplices are the maps over `c`
from the product of `W` with the `n`-simplex. -/
def mapsOver (W Y : Over c) : SSet.{u} where
  obj n := cylinderOver W (SSet.stdSimplex.obj n.unop) ⟶ Y
  map θ := ↾fun h => cylinderOver.map (𝟙 W) (SSet.stdSimplex.map θ.unop) ≫ h
  map_id n := ConcreteCategory.hom_ext _ _ fun h => by
    exact (congrArg (· ≫ h) (cylinderOver.map_id W (SSet.stdSimplex.map_id n.unop))).trans
      (Category.id_comp h)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun h => by
    have e := cylinderOver.map_map (𝟙 W) (SSet.stdSimplex.map θ'.unop) (𝟙 W)
      (SSet.stdSimplex.map θ.unop)
    rw [Category.comp_id, ← SSet.stdSimplex.map_comp] at e
    exact (congrArg (· ≫ h) e.symm).trans (Category.assoc _ _ _)

/-- The map given by a map `e` to `Y` from the product of `H` and `X` over `c`: it takes a map `h`
from `W` to `H` to the map from the product of `W` and `X` to `Y` that is `h` on the first factor,
followed by `e`. -/
def evaluationOver {H X Y : Over c} (e : H ⊗ X ⟶ Y) (W : Over c) :
    mapsOver W H ⟶ mapsOver (W ⊗ X) Y where
  app n := ↾fun h : cylinderOver W _ ⟶ H =>
    lift (cylinderOver.map (fst W X) (𝟙 _) ≫ h) (cylinderOver.proj _ _ ≫ snd W X) ≫ e
  naturality m n θ := ConcreteCategory.hom_ext _ _ fun h => by
    have key : ∀ {K L : SSet.{u}} (g : K ⟶ L) (h : cylinderOver W L ⟶ H),
        lift (cylinderOver.map (fst W X) (𝟙 K) ≫ cylinderOver.map (𝟙 W) g ≫ h)
          (cylinderOver.proj _ _ ≫ snd W X) ≫ e = cylinderOver.map (𝟙 (W ⊗ X)) g ≫
            lift (cylinderOver.map (fst W X) (𝟙 L) ≫ h) (cylinderOver.proj _ _ ≫ snd W X) ≫ e := by
      intro K L g h
      rw [comp_lift_assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        cylinderOver.map_map, cylinderOver.map_map, cylinderOver.map_proj]
      simp
    exact key (SSet.stdSimplex.map θ.unop) h

end Over

namespace SmallPresentation

/-- The objects of the slice over `c`: injective fibrations from local diagrams to `c`. -/
def IsFibrantOver (P : SmallPresentation.{u}) {c : P.shape ⥤ SSet.{u}} (X : Over c) : Prop :=
  SimplicialPresheaf.IsLocal P.maps X.left ∧ SimplicialPresheaf.injectiveFibrations P.shape X.hom

/-- The slice over `c` of the infinity-category presented by `P` **has internal homs**: for all
objects `X` and `Y` over `c` there are an object `H` over `c`, the internal hom from `X` to `Y`, and
an evaluation map `e` to `Y` from the product of `H` and `X` over `c`, such that for each object `W`
over `c` the maps from `W` to `H` correspond to the maps to `Y` from the product of `W` and `X`:
composition with `e` is a weak equivalence of simplicial sets of maps.

See more: schommer-pries-dualizability-low-dimensional p.60
Convention: `c` is a local diagram; products and maps are those over `c`; an object `W` need not be a fibration over `c`, since `X` is one. -/
def HasInternalHomsOver (P : SmallPresentation.{u}) (c : P.shape ⥤ SSet.{u}) : Prop :=
  ∀ X Y : Over c, P.IsFibrantOver X → P.IsFibrantOver Y →
    ∃ (H : Over c) (e : H ⊗ X ⟶ Y), P.IsFibrantOver H ∧
      ∀ W : Over c, SimplicialPresheaf.IsLocal P.maps W.left →
        SSet.weakEquivalences (evaluationOver e W)

end SmallPresentation

end Published3

end
