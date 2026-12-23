/-
The functor of equivariantizations induced by a functor of braided G-crossed categories.
-/
import Canon.TensorCat.Gauging.CrossedFunctor
import Canon.TensorCat.Equivariantization.Monoidal

/-!
# Functoriality of the equivariantization

A functor `(F, η)` of braided `G`-crossed categories sends an equivariant object `(X, u)` to
`F X` with the isomorphisms `η_g⁻¹` followed by `F u_g`. This is a monoidal functor of the
equivariantizations.

* `TensorCat.BraidedGCrossed.Hom.equivariantFunctor`: this functor.
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' u u'

namespace TensorCat

namespace BraidedGCrossed.Hom

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

/-- The image of an equivariant object: `F X` with the isomorphisms `η_g⁻¹` followed by
`F u_g`. -/
def equivariantObj (F : Hom S S') (X : Equivariant S.action) : Equivariant S'.action where
  obj := F.functor.obj X.obj
  u g := ((F.η g).app X.obj).symm ≪≫ F.functor.mapIso (X.u g)
  comm g h := by
    have h₂ := (F.η g).inv.naturality (X.u h).hom
    simp only [Functor.comp_map, Functor.comp_obj] at h₂
    have h₃ : (S'.action.F g).map ((F.η h).inv.app X.obj) ≫
        (F.η g).inv.app ((S.action.F h).obj X.obj) ≫
          F.functor.map ((S.action.γ g h).hom.app X.obj) =
        (S'.action.γ g h).hom.app (F.functor.obj X.obj) ≫ (F.η (g * h)).inv.app X.obj := by
      rw [← cancel_mono ((F.η (g * h)).hom.app X.obj)]
      simp only [Category.assoc, Iso.inv_hom_id_app]
      rw [← F.η_γ g h X.obj, Iso.inv_hom_id_app_assoc]
      simp only [Functor.comp_obj, Category.comp_id]
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
      simp
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
      Category.assoc]
    rw [reassoc_of% h₂, ← Functor.map_comp, X.comm g h, Functor.map_comp, reassoc_of% h₃]

/-- The functor of equivariantizations induced by a functor `(F, η)` of braided `G`-crossed
categories: `(X, u)` goes to `F X` with the isomorphisms `η_g⁻¹` followed by `F u_g`, and a
morphism `f` to `F f`. Its monoidal structure is that of `F` (`equivariantFunctor_monoidal`).

See more: dgno-braided-fusion-i p.49
See more: standard textbooks
Convention: this is the value of `C ↦ C^G` on a 1-morphism `(F, η)`, an underlying functor with the monoidal structure of `F`; `η_g : F T_g ≅ T'_g F` enters inverted, as `u'_g = η_g⁻¹ ≫ F u_g`; any linear monoidal categories are allowed. -/
def equivariantFunctor (F : Hom S S') : Equivariant S.action ⥤ Equivariant S'.action where
  obj := F.equivariantObj
  map {X Y} f := ⟨F.functor.map f.1, fun g => by
    have h := (F.η g).inv.naturality f.1
    simp only [Functor.comp_map, Functor.comp_obj] at h
    simp only [equivariantObj, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
      Category.assoc]
    rw [reassoc_of% h, ← Functor.map_comp, f.2 g, Functor.map_comp]⟩
  map_id X := Equivariant.hom_ext (F.functor.map_id X.obj)
  map_comp f f' := Equivariant.hom_ext (F.functor.map_comp f.1 f'.1)

theorem ε_isHom (F : Hom S S') :
    Equivariant.IsHom (𝟙_ (Equivariant S'.action)) (F.equivariantObj (𝟙_ (Equivariant S.action)))
      (Functor.Monoidal.εIso F.functor).hom := fun g => by
  have h₁ := NatTrans.IsMonoidal.unit (τ := (F.η g).hom)
  simp only [comp_ε, Category.assoc] at h₁
  change (S'.action.F g).map (ε F.functor) ≫ (F.η g).inv.app (𝟙_ C) ≫
      F.functor.map (Functor.OplaxMonoidal.η (S.action.F g)) =
      Functor.OplaxMonoidal.η (S'.action.F g) ≫ ε F.functor
  rw [← cancel_epi (ε (S'.action.F g)), ← reassoc_of% h₁, Iso.hom_inv_id_app_assoc,
    Functor.Monoidal.ε_η_assoc]
  simp [← Functor.map_comp]

theorem μ_isHom (F : Hom S S') (X Y : Equivariant S.action) :
    Equivariant.IsHom (F.equivariantObj X ⊗ F.equivariantObj Y) (F.equivariantObj (X ⊗ Y))
      (Functor.Monoidal.μIso F.functor X.obj Y.obj).hom := fun g => by
  have h₁ := NatTrans.IsMonoidal.tensor (τ := (F.η g).hom) X.obj Y.obj
  simp only [comp_μ, Category.assoc] at h₁
  have h₂ : (S'.action.F g).map (μ F.functor X.obj Y.obj) ≫
      (F.η g).inv.app (X.obj ⊗ Y.obj) =
        δ (S'.action.F g) (F.functor.obj X.obj) (F.functor.obj Y.obj) ≫
          ((F.η g).inv.app X.obj ⊗ₘ (F.η g).inv.app Y.obj) ≫
            μ F.functor ((S.action.F g).obj X.obj) ((S.action.F g).obj Y.obj) ≫
              F.functor.map (μ (S.action.F g) X.obj Y.obj) := by
    rw [← cancel_mono ((F.η g).hom.app (X.obj ⊗ Y.obj))]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    rw [h₁, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
    simp
  change (S'.action.F g).map (μ F.functor X.obj Y.obj) ≫ (F.η g).inv.app (X.obj ⊗ Y.obj) ≫
      F.functor.map (δ (S.action.F g) X.obj Y.obj ≫ ((X.u g).hom ⊗ₘ (Y.u g).hom)) =
    (δ (S'.action.F g) (F.functor.obj X.obj) (F.functor.obj Y.obj) ≫
      (((F.η g).inv.app X.obj ≫ F.functor.map (X.u g).hom) ⊗ₘ
        ((F.η g).inv.app Y.obj ≫ F.functor.map (Y.u g).hom))) ≫ μ F.functor X.obj Y.obj
  rw [reassoc_of% h₂]
  simp [← tensorHom_comp_tensorHom, μ_natural, ← Functor.map_comp_assoc]

/-- The induced functor is monoidal, with the structure maps of `F`. -/
instance equivariantFunctor_monoidal (F : Hom S S') : F.equivariantFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Equivariant.isoMk (Functor.Monoidal.εIso F.functor) F.ε_isHom
      μIso := fun X Y =>
        Equivariant.isoMk (Functor.Monoidal.μIso F.functor X.obj Y.obj) (F.μ_isHom X Y)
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

end BraidedGCrossed.Hom

end TensorCat
