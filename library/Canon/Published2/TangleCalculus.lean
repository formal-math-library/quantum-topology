/-
The Reshetikhin–Turaev functor as a braided monoidal functor.
-/
import Canon.Published2.GraphRibbon
import Canon.TensorCat.TangleCalculus

/-!
# The Reshetikhin–Turaev functor is a braided monoidal functor

The Reshetikhin–Turaev functor of a ribbon category `C` goes from the category of `C`-coloured
ribbon graphs to `C`.  It carries ribbon graphs side by side to the tensor product of their values
and crossings to braidings.

## Main definition

* `Published2.TangleCalculus.braided r`: the functor of the ribbon category given by `r` as a
  braided monoidal functor.
-/

universe v u

open CategoryTheory MonoidalCategory RibbonDiagramB

namespace Published2.TangleCalculus

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The **Reshetikhin–Turaev functor as a braided monoidal functor**.  For a ribbon category `C` the
functor `F` from the category of `C`-coloured ribbon graphs to `C` takes the row `X` followed by the
row `Y` to `F(X) ⊗ F(Y)` and the empty row to the unit object.  So it is a monoidal functor whose
comparison isomorphisms `F(X) ⊗ F(Y) ⟶ F(X ⊗ Y)` and `𝟙 ⟶ F(∅)` are identities.  It is braided, as
it takes the crossing of two rows to the braiding of their objects.

See more: cooke-excision-skein-categories p.6
See more: costantino-geer-patureau-surgery-non-semisimple p.23
Convention: the category `C` need not be strict; rows are bracketed, and the functor carries the rebracketings to the associators and unitors of `C`. -/
instance braided (r : TensorCat.RibbonStructure C) : r.tangleCalculus.Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso X Y := Iso.refl _
      μIso_hom_natural_left f Z := by
        obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
        exact (Category.comp_id _).trans ((tensorHom_id _ _).symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right Z f := by
        obtain ⟨T, rfl⟩ := GraphCat.Hom.mk_surjective f
        exact (Category.comp_id _).trans ((id_tensorHom _ _).symm.trans (Category.id_comp _).symm)
      associativity X Y Z :=
        have h (X Y Z : C) : 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
            (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z) := by simp
        h (obj X) (obj Y) (obj Z)
      left_unitality X :=
        have h (X : C) : (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom := by simp
        h (obj X)
      right_unitality X :=
        have h (X : C) : (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom := by simp
        h (obj X) }
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

end Published2.TangleCalculus
