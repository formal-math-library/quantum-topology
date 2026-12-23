/-
The Γ-category of a symmetric monoidal category.
-/
import Canon.Published3.HigherCategory.SumDiagram

/-!
# The Γ-category of a symmetric monoidal category

A symmetric monoidal category `C` gives a functor from finite pointed sets to categories.  Its value
at a set with `m` elements besides the base point is equivalent to the `m`-th power of `C`, and the
maps of pointed sets act by tensor products.

## Main definitions

* `Published3.gammaCategory C`: the Γ-category of a symmetric monoidal category `C`.
-/

universe v u

open CategoryTheory

namespace Published3

/-- The preimage of a set of elements under a pointed map. -/
def UnbasedSet.preimage {A B : FinitePointed} (S : UnbasedSet B) (f : A ⟶ B) : UnbasedSet A :=
  ⟨f.hom.toFun ⁻¹' S.1, fun h => S.2 ((congrArg S.1 f.hom.map_point).mp h)⟩

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- The image of sum diagrams under a pointed map `f`: its object at a set is the object at the
preimage of the set. -/
def SumDiagram.map {A B : FinitePointed} (f : A ⟶ B) : SumDiagram C A ⥤ SumDiagram C B where
  obj X :=
    { obj S := X.obj (S.preimage f)
      sum h hR := X.sum (h.preimage _) (congrArg (f.hom.toFun ⁻¹' ·) hR)
      obj_empty h := X.obj_empty (congrArg (f.hom.toFun ⁻¹' ·) h)
      sum_empty hE _ _ := X.sum_empty (congrArg (f.hom.toFun ⁻¹' ·) hE) _ _
      sum_comm _ _ _ := X.sum_comm _ _ _
      sum_assoc _ _ _ _ _ _ _ _ := X.sum_assoc _ _ _ _ _ _ _ _ }
  map u :=
    { app S := u.app (S.preimage f)
      app_empty h := u.app_empty (congrArg (f.hom.toFun ⁻¹' ·) h)
      naturality _ _ := u.naturality _ _ }

/-- The **Γ-category of a symmetric monoidal category** `C`: the functor from finite pointed sets to
categories whose value at `A` is the category of sum diagrams in `C` over `A`.  A pointed map takes
a sum diagram to the one whose object at a set is the object at the preimage of the set, with the
same isomorphisms.

See more: schwede-symmetric-spectra p.165
Convention: stated for every symmetric monoidal category, where the source has a small permutative category, whose tensor product is strictly associative with a strict unit. -/
def gammaCategory : FinitePointed ⥤ Cat.{v, max u v} where
  obj A := Cat.of (SumDiagram C A)
  map f := (SumDiagram.map C f).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

end Published3
