import Canon.TensorCat.Equivariantization.Basic
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The copy of the representations in an equivariantization

A fusion category contains the finite dimensional vector spaces, as the direct sums of copies of the
unit object. For an action of a group `G` on the fusion category, the equivariant objects of this
kind are the representations of `G`.
-/

namespace Published2.Equivariantization

open CategoryTheory Limits MonoidalCategory TensorCat

universe w v u

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [HasZeroMorphisms C]

/-- The **copy of `Rep(G)` in the equivariantization** of `C` for an action `T` of the group `G`:
the equivariant objects whose underlying object is a direct sum of finitely many copies of the unit
object of `C`.

See more: dgno-braided-fusion-i p.49
See more: egno-tensor-categories p.272
Convention: as a property of objects, which determines a full subcategory; `C` is any monoidal category with zero morphisms. -/
def repObjects (T : GroupAction G C) : ObjectProperty (Equivariant T) := fun X ↦
  ∃ (n : ℕ) (b : Bicone fun _ : Fin n ↦ 𝟙_ C), Nonempty b.IsBilimit ∧ Nonempty (X.obj ≅ b.pt)

end Published2.Equivariantization
