import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.LeftUnitNatural
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Pentagon
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.RightUnitNatural
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Triangle
import Canon.Other.Proofs.TQFT.CornerBordism.Category
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# The bicategory of bordisms with corners

Closed oriented `d`-manifolds, oriented bordisms between them and classes of bordisms with
corners between those form a bicategory. For `d = 1` it is the bicategory of oriented circles,
surfaces and three-manifolds.

## Main definitions

* `Canon.BordismBicategory d`, with its bicategory structure.
-/

open CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

/-- The objects of the bicategory of oriented bordisms with corners: closed oriented `d`-manifolds.
A 1-morphism is a bordism, composed by gluing, a 2-morphism a class of bordisms with corners.

-/
structure BordismBicategory (d : ℕ) : Type 1 where
  /-- The underlying closed oriented manifold. -/
  manifold : ClosedOrientedManifold d

namespace BordismBicategory

open CornerBordism Bordism.Iso

variable {d : ℕ}

/-- The bicategory structure: the identity is the cylinder, composition glues along the common
boundary, whiskering glues along the side, and the structural 2-morphisms are the classes of
mapping cylinders of the canonical diffeomorphisms.

-/
instance bicategory : Bicategory.{1, 1} (BordismBicategory d) where
  Hom X Y := Bordism X.manifold Y.manifold
  id X := X.manifold.idCylinder
  comp f g := Bordism.comp f g
  homCategory X Y := Bordism.category
  whiskerLeft f _ _ η := hcompHom (𝟙 f) η
  whiskerRight η h := hcompHom η (𝟙 h)
  associator f g h := Bordism.associatorIso f g h
  leftUnitor f := Bordism.leftUnitorIso f
  rightUnitor f := Bordism.rightUnitorIso f
  whiskerLeft_id {a b c} f g := hcompHom_id f g
  whiskerLeft_comp {a b c} f {g h i} η θ := by
    rw [← hcompHom_comp, Category.comp_id]
  id_whiskerLeft {a b f g} η := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hcompHom_leftUnit η
  comp_whiskerLeft {a b c e} f g {h h'} η := by
    rw [← Category.assoc, Iso.eq_comp_inv, ← hcompHom_id f g]
    exact hcompHom_assoc (𝟙 f) (𝟙 g) η
  id_whiskerRight {a b c} f g := hcompHom_id f g
  comp_whiskerRight {a b c f g h} η θ i := by
    rw [← hcompHom_comp, Category.comp_id]
  whiskerRight_id {a b f g} η := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hcompHom_rightUnit η
  whiskerRight_comp {a b c e f f'} η g h := by
    rw [Iso.eq_inv_comp, ← hcompHom_id g h]
    exact (hcompHom_assoc η (𝟙 g) (𝟙 h)).symm
  whisker_assoc {a b c e} f {g g'} η h := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact hcompHom_assoc (𝟙 f) η (𝟙 h)
  whisker_exchange {a b c f g h i} η θ := by
    rw [← hcompHom_comp, ← hcompHom_comp, Category.id_comp, Category.comp_id, Category.id_comp,
      Category.comp_id]
  pentagon {a b c e e'} f g h i := by
    rw [← toCategoryIso_refl f, ← toCategoryIso_refl i, hcompHom_toCategoryIso,
      hcompHom_toCategoryIso, ← toCategoryIso_trans, ← toCategoryIso_trans, ← toCategoryIso_trans,
      ← assoc_pentagon f g h i]
    rfl
  triangle {a b c} f g := by
    rw [← toCategoryIso_refl f, ← toCategoryIso_refl g, hcompHom_toCategoryIso,
      hcompHom_toCategoryIso]
    exact triangle_toCategoryIso f g

/-- A bordism between the manifolds of two objects, as a 1-morphism. -/
abbrev homMk₁ {X Y : BordismBicategory d} (W : Bordism X.manifold Y.manifold) : X ⟶ Y :=
  W

/-- The 2-morphism that a bordism with corners represents.
-/
abbrev homMk₂ {X Y : BordismBicategory d} {W W' : X ⟶ Y} (M : CornerBordism W W') : W ⟶ W' :=
  CornerBordism.homMk M

end BordismBicategory

end Canon
