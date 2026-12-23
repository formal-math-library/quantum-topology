import Canon.TensorCat.Centralizer
import Canon.TensorCat.Witt

/-!
# The non-degenerate braided fusion categories over a field

The categories whose classes form the categorical Witt group, with their Deligne products and the
Drinfeld centres among them.

## Main definitions

* `TensorCat.NondegenerateBraidedFusionCat k`: the non-degenerate braided fusion categories
  over `k`, with objects in `Type (v + 1)` and morphisms in `Type v`.
* `TensorCat.NondegenerateBraidedFusionCat.IsProduct C D P`: `P` is a Deligne product of `C`
  and `D`.
* `TensorCat.NondegenerateBraidedFusionCat.IsCenter Z`: `Z` is the Drinfeld centre of a fusion
  category.
-/

universe w v

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The non-degenerate braided fusion categories over the field `k`: the `k`-linear monoidal
categories `Obj` with a braiding that are fusion categories over `k` and whose Müger centre is
trivial, every object that centralizes all objects being a finite direct sum of copies of the
unit object.  The objects form a type in the universe above that of the morphisms. -/
def NondegenerateBraidedFusionCat (k : Type w) [Field k] : Type max w (v + 2) :=
  Σ' (Obj : Type (v + 1)) (_ : Category.{v} Obj) (_ : Preadditive Obj) (_ : Linear k Obj)
    (_ : MonoidalCategory Obj) (_ : BraidedCategory Obj),
    IsFusion k Obj ∧ HasTrivialMugerCenter Obj

namespace NondegenerateBraidedFusionCat

variable {k : Type w} [Field k]

/-- The type of objects of a non-degenerate braided fusion category. -/
abbrev Obj (C : NondegenerateBraidedFusionCat.{w, v} k) : Type (v + 1) :=
  C.1

/-- The morphisms of a non-degenerate braided fusion category and their composition. -/
abbrev category (C : NondegenerateBraidedFusionCat.{w, v} k) : Category.{v} C.Obj :=
  C.2.1

attribute [local instance] category

/-- The sums of morphisms of a non-degenerate braided fusion category. -/
abbrev preadditive (C : NondegenerateBraidedFusionCat.{w, v} k) : Preadditive C.Obj :=
  C.2.2.1

attribute [local instance] preadditive

/-- The multiples of the morphisms of a non-degenerate braided fusion category by the scalars
of `k`. -/
abbrev linear (C : NondegenerateBraidedFusionCat.{w, v} k) : Linear k C.Obj :=
  C.2.2.2.1

/-- The tensor product of a non-degenerate braided fusion category. -/
abbrev monoidalCategory (C : NondegenerateBraidedFusionCat.{w, v} k) : MonoidalCategory C.Obj :=
  C.2.2.2.2.1

attribute [local instance] linear monoidalCategory

/-- The braiding of a non-degenerate braided fusion category. -/
abbrev braidedCategory (C : NondegenerateBraidedFusionCat.{w, v} k) : BraidedCategory C.Obj :=
  C.2.2.2.2.2.1

attribute [local instance] braidedCategory

/-- The non-degenerate braided fusion category `P` is a Deligne product of `C` and `D`: some
monoidal functor `T : C × D ⥤ P`, braided for the product braiding of `C × D`, exhibits `P` as
the Deligne product of the linear categories `C` and `D`. -/
def IsProduct (C D P : NondegenerateBraidedFusionCat.{w, v} k) : Prop :=
  ∃ (T : C.Obj × D.Obj ⥤ P.Obj) (_ : T.Monoidal), IsDeligneProduct k T ∧ IsProdBraided T

/-- The non-degenerate braided fusion category `Z` is the Drinfeld centre of a fusion
category: for some fusion category `A` over `k`, and for the additive and `k`-linear structure
of its Drinfeld centre `Z(A)` that is inherited from `A`, the braided categories `Z` and `Z(A)`
are braided equivalent. -/
def IsCenter (Z : NondegenerateBraidedFusionCat.{w, v} k) : Prop :=
  ∃ (A : Type (v + 1)) (_ : Category.{v} A) (_ : Preadditive A) (_ : Linear k A)
    (_ : MonoidalCategory A) (_ : MonoidalPreadditive A) (_ : MonoidalLinear k A),
    IsFusion k A ∧
      ∃ (_ : Preadditive (DrinfeldCenter A)) (_ : Linear k (DrinfeldCenter A)),
        DrinfeldCenter.IsInherited k A ∧ IsBraidedEquivalent k Z.Obj (DrinfeldCenter A)

end NondegenerateBraidedFusionCat

end TensorCat
