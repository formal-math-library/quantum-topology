/-
The monoidal functor between equivariantizations that an equivariant monoidal functor induces.
-/
import Canon.Published2.EquivariantFunctor.Equivariantization
import Canon.TensorCat.Equivariantization.Monoidal

/-!
# Equivariant monoidal functors

Let a group `G` act on two monoidal categories `C` and `D` by monoidal functors. A monoidal functor
from `C` to `D` respects the actions when it is a `G`-equivariant functor whose isomorphisms
`F T_g ≅ T'_g F` are monoidal. It then induces a monoidal functor from `C^G` to `D^G`.

## Main definitions

* `Published2.EquivariantMonoidalFunctor T T'`: the monoidal functors that respect the actions.
* `Published2.EquivariantMonoidalFunctor.equivariantization F`: the functor between the
  equivariantizations.
* `Published2.EquivariantMonoidalFunctor.equivariantizationMonoidal F`: its monoidal structure.
-/

namespace Published2

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' u u'

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

section

variable {A : C ⥤ C} {B : D ⥤ D} {F : C ⥤ D} [A.Monoidal] [B.Monoidal] [F.Monoidal]
  (s : A ⋙ F ≅ F ⋙ B) [NatTrans.IsMonoidal s.hom]

private theorem map_ε_comp_inv_app :
    B.map (ε F) ≫ s.inv.app (𝟙_ C) ≫ F.map (η A) = η B ≫ ε F := by
  have h := NatTrans.IsMonoidal.unit (τ := s.hom)
  simp only [comp_ε, Category.assoc] at h
  rw [← cancel_epi (ε B), ← reassoc_of% h, Iso.hom_inv_id_app_assoc, Functor.Monoidal.ε_η_assoc]
  simp [← Functor.map_comp]

private theorem map_μ_comp_inv_app {X Y : C} (u : A.obj X ⟶ X) (v : A.obj Y ⟶ Y) :
    B.map (μ F X Y) ≫ s.inv.app (X ⊗ Y) ≫ F.map (δ A X Y ≫ (u ⊗ₘ v)) =
      (δ B (F.obj X) (F.obj Y) ≫
        ((s.inv.app X ≫ F.map u) ⊗ₘ (s.inv.app Y ≫ F.map v))) ≫ μ F X Y := by
  have h := NatTrans.IsMonoidal.tensor (τ := s.hom) X Y
  simp only [comp_μ, Category.assoc] at h
  have h' : B.map (μ F X Y) ≫ s.inv.app (X ⊗ Y) =
      δ B (F.obj X) (F.obj Y) ≫ (s.inv.app X ⊗ₘ s.inv.app Y) ≫ μ F (A.obj X) (A.obj Y) ≫
        F.map (μ A X Y) := by
    rw [← cancel_mono (s.hom.app (X ⊗ Y))]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    rw [h, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
    simp
  rw [reassoc_of% h']
  simp [← tensorHom_comp_tensorHom, μ_natural, ← Functor.map_comp_assoc]

end

/-- A monoidal functor that respects the actions `T` and `T'` of a group `G` on two monoidal
categories: a `G`-equivariant functor with a monoidal structure, such that its isomorphism for `g`,
from `T_g` followed by the functor to the functor followed by `T'_g`, is an isomorphism of monoidal
functors for every `g`.

See more: dgno-braided-fusion-i p.39
Convention: the categories and the functor need not be linear. -/
structure EquivariantMonoidalFunctor (T : GroupAction G C) (T' : GroupAction G D) extends
    EquivariantFunctor T.toCategoryGroupAction T'.toCategoryGroupAction where
  /-- The monoidal structure of the functor. -/
  [monoidal : functor.Monoidal]
  /-- The isomorphisms of the equivariant functor are monoidal. -/
  isMonoidal (g : G) :
    NatTrans.IsMonoidal (F₁ := T.F g ⋙ functor) (F₂ := functor ⋙ T'.F g) (iso g).hom

namespace EquivariantMonoidalFunctor

variable {T : GroupAction G C} {T' : GroupAction G D}

instance monoidalFunctor (F : EquivariantMonoidalFunctor T T') : F.functor.Monoidal :=
  F.monoidal

/-- The functor between the equivariantizations of two monoidal categories with actions of `G`
that a monoidal functor `F` respecting the actions induces: it is the functor of equivariant
objects that `F` induces as a `G`-equivariant functor.

See more: dgno-braided-fusion-i p.39 -/
def equivariantization (F : EquivariantMonoidalFunctor T T') : Equivariant T ⥤ Equivariant T' :=
  (EquivariantObject.equivalenceEquivariant T).functor ⋙
    F.toEquivariantFunctor.equivariantization ⋙
      (EquivariantObject.equivalenceEquivariant T').inverse

private theorem isHom_ε (F : EquivariantMonoidalFunctor T T') :
    Equivariant.IsHom (𝟙_ (Equivariant T')) (F.equivariantization.obj (𝟙_ (Equivariant T)))
      (Functor.Monoidal.εIso F.functor).hom := fun g =>
  have := F.isMonoidal g
  map_ε_comp_inv_app (A := T.F g) (B := T'.F g) (F.iso g)

private theorem isHom_μ (F : EquivariantMonoidalFunctor T T') (X Y : Equivariant T) :
    Equivariant.IsHom (F.equivariantization.obj X ⊗ F.equivariantization.obj Y)
      (F.equivariantization.obj (X ⊗ Y)) (Functor.Monoidal.μIso F.functor X.obj Y.obj).hom :=
  fun g =>
  have := F.isMonoidal g
  map_μ_comp_inv_app (A := T.F g) (B := T'.F g) (F.iso g) (X.u g).hom (Y.u g).hom

/-- The functor between equivariantizations that a monoidal functor `F` respecting the actions
induces is monoidal: the structure isomorphisms of `F` are isomorphisms of equivariant objects.

See more: dgno-braided-fusion-i p.39 -/
instance equivariantizationMonoidal (F : EquivariantMonoidalFunctor T T') :
    F.equivariantization.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Equivariant.isoMk (Functor.Monoidal.εIso F.functor) F.isHom_ε
      μIso := fun X Y =>
        Equivariant.isoMk (Functor.Monoidal.μIso F.functor X.obj Y.obj) (F.isHom_μ X Y)
      μIso_hom_natural_left := fun f X' =>
        Equivariant.hom_ext (μ_natural_left F.functor f.1 X'.obj)
      μIso_hom_natural_right := fun X' f =>
        Equivariant.hom_ext (μ_natural_right F.functor X'.obj f.1)
      associativity := fun X Y Z =>
        Equivariant.hom_ext (Functor.LaxMonoidal.associativity F.functor X.obj Y.obj Z.obj)
      left_unitality := fun X =>
        Equivariant.hom_ext (Functor.LaxMonoidal.left_unitality F.functor X.obj)
      right_unitality := fun X =>
        Equivariant.hom_ext (Functor.LaxMonoidal.right_unitality F.functor X.obj) }

end EquivariantMonoidalFunctor

end Published2
