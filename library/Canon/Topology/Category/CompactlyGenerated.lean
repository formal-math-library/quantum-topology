import Mathlib.Topology.Category.CompactlyGenerated
import Mathlib.Topology.Convenient.ContinuousMapGeneratedBy


universe u v w

open CategoryTheory Topology TopologicalSpace

namespace TopCat

def toCompactlyGenerated : TopCat.{w} ⥤ CompactlyGenerated.{u, w} where
  obj X :=
    { toTop := @TopCat.of X (compactlyGenerated.{u} X)
      is_compactly_generated := by
        have hF : Continuous[_, compactlyGenerated.{u} X]
            (fun x : (Σ i : (S : CompHaus.{u}) × C(S, X), i.1) => x.1.2 x.2) :=
          continuous_coinduced_rng
        have hk : ∀ (S : CompHaus.{u}) (g : C(S, X)), Continuous[_, compactlyGenerated.{u} X] g :=
          fun S g => by
            have hσ := continuous_sigmaMk
              (σ := fun i : (S : CompHaus.{u}) × C(S, X) => (i.1 : Type u)) (i := ⟨S, g⟩)
            let : TopologicalSpace X := compactlyGenerated.{u} X
            exact hF.comp hσ
        exact @uCompactlyGeneratedSpace_of_continuous_maps X (compactlyGenerated.{u} X)
          fun {Z} _ f hf => @continuous_from_compactlyGenerated X Z X.str _ f
            fun S g => hf S (@ContinuousMap.mk S X _ (compactlyGenerated.{u} X) g (hk S g)) }
  map {X Y} f := ConcreteCategory.ofHom (C := CompactlyGenerated.{u, w})
    (@ContinuousMap.mk X Y (compactlyGenerated.{u} X) (compactlyGenerated.{u} Y) f <|
      @continuous_from_compactlyGenerated X Y X.str (compactlyGenerated.{u} Y) f fun S g => by
        have hF : Continuous[_, compactlyGenerated.{u} Y]
            (fun x : (Σ i : (S : CompHaus.{u}) × C(S, Y), i.1) => x.1.2 x.2) :=
          continuous_coinduced_rng
        have hσ := continuous_sigmaMk
          (σ := fun i : (S : CompHaus.{u}) × C(S, Y) => (i.1 : Type u)) (i := ⟨S, f.hom.comp g⟩)
        let : TopologicalSpace Y := compactlyGenerated.{u} Y
        exact hF.comp hσ)


lemma toCompactlyGenerated_obj_coe (X : TopCat.{w}) :
    (toCompactlyGenerated.{u, w}.obj X : Type w) = X :=
  rfl

@[simp]
lemma toCompactlyGenerated_map_apply {X Y : TopCat.{w}} (f : X ⟶ Y) (x : X) :
    (toCompactlyGenerated.{u, w}.map f) x = f x :=
  rfl

end TopCat

namespace Topology

def KContinuous {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ContinuousGeneratedBy (fun K : CompHaus.{u} => (K : Type u)) f

end Topology
