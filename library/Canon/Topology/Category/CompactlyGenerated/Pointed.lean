import Canon.Topology.Category.CompactlyGenerated
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.CompactOpen


universe u v w

open CategoryTheory Topology TopologicalSpace

def IsCompactlyClosed {X : Type v} [TopologicalSpace X] (s : Set X) : Prop :=
  ∀ (K : CompHaus.{u}) (g : C(K, X)), IsClosed (g ⁻¹' s)

@[univ_out_params]
class WeakHausdorffSpace (X : Type v) [TopologicalSpace X] : Prop where
  isClosed_range : ∀ (K : CompHaus.{u}) (g : C(K, X)), IsClosed (Set.range g)

abbrev CGWHTop : Type (w + 1) :=
  ObjectProperty.FullSubcategory fun X : CompactlyGenerated.{u, w} => WeakHausdorffSpace.{u} X

abbrev PointedCGWHTop : Type (w + 1) :=
  Under (T := CGWHTop.{u, w})
    ⟨CompactlyGenerated.of.{u} PUnit.{w + 1}, by constructor; intros; exact isClosed_discrete _⟩

@[instance_reducible]
def ContinuousMap.compHausOpen (X : Type v) (Y : Type w) [TopologicalSpace X]
    [TopologicalSpace Y] : TopologicalSpace C(X, Y) :=
  ⨅ (K : CompHaus.{u}) (f : C(K, X)), .induced (fun φ : C(X, Y) => φ.comp f) compactOpen

def TopCat.mappingSpace (X Y : TopCat.{w}) : CompactlyGenerated.{u, w} :=
  TopCat.toCompactlyGenerated.{u, w}.obj (@TopCat.of C(X, Y) (ContinuousMap.compHausOpen.{u} X Y))

def PointedCGWHTop.mappingSpace (X Y : PointedCGWHTop.{u, w}) :
    Under (CompactlyGenerated.of.{u} PUnit.{w + 1}) :=
  Under.mk (Y := TopCat.toCompactlyGenerated.{u, w}.obj (TopCat.of
      {φ : TopCat.mappingSpace.{u, w} X.right.obj.toTop Y.right.obj.toTop //
        (show C(X.right.obj.toTop, Y.right.obj.toTop) from φ) (X.hom.hom PUnit.unit) =
          Y.hom.hom PUnit.unit}))
    (ConcreteCategory.ofHom (C := CompactlyGenerated.{u, w})
      (ContinuousMap.const _ ⟨ContinuousMap.const _ (Y.hom.hom PUnit.unit), rfl⟩))


@[simp]
lemma TopCat.mappingSpace_coe (X Y : TopCat.{w}) :
    (TopCat.mappingSpace.{u, w} X Y : Type w) = C(X, Y) :=
  rfl
