/-
The 3-category of separable tensor categories, by its cells.
-/
import Canon.TensorCat.TC.Subcategory

/-!
# The 3-category of separable tensor categories

Over a perfect field `k`, the separable tensor categories, the finite semisimple bimodule
categories between them, the bimodule functors between these and the transformations of
bimodule functors form a 3-category `TC_sep`, which inherits its identities, its
compositions and its symmetric monoidal structure from the 3-category of finite tensor
categories.

In this library the 3-category of finite tensor categories is described by its cells, and
a symmetric monoidal sub-3-category by the cells that it keeps (`TensorCat.SubThreeCat`).
So `TC_sep` is described here by a condition on a sub-3-category, which at most one
sub-3-category satisfies.

* `TensorCat.SubThreeCat.IsSeparableSubcategory S`: the sub-3-category `S` is `TC_sep`.
* `TensorCat.SubThreeCat.IsSeparableSubcategory.Cells`: the same condition on four
  arbitrary classes of cells.
-/

namespace TensorCat

open CategoryTheory

universe w

variable {k : Type w} [Field k]

namespace SubThreeCat

/-- Four classes `obj`, `one`, `two` and `three` of objects, 1-morphisms, 2-morphisms and
3-morphisms of the 3-category of finite tensor categories are the cells of `TC_sep` when
* the objects are the separable tensor categories;
* the 1-morphisms are the bimodule categories between two objects that are semisimple;
* the 2-morphisms are all the bimodule functors between two 1-morphisms;
* the 3-morphisms are all the transformations of bimodule functors between two
  2-morphisms. -/
def IsSeparableSubcategory.Cells (obj : FinTensorCat.{w, w, w + 1} k → Prop)
    (one : ∀ {C D : FinTensorCat.{w, w, w + 1} k}, FinBimodCat k C D → Prop)
    (two : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D}, (M ⟶ N) → Prop)
    (three : ∀ {C D : FinTensorCat.{w, w, w + 1} k} {M N : FinBimodCat k C D} {f g : M ⟶ N},
      (f ⟶ g) → Prop) : Prop :=
  (∀ C, obj C ↔ IsSeparable k C.carrier) ∧
    (∀ (C D) (M : FinBimodCat k C D), one M ↔ obj C ∧ obj D ∧ IsSemisimple M.carrier) ∧
      (∀ (C D) (M N : FinBimodCat k C D) (f : M ⟶ N), two f ↔ one M ∧ one N) ∧
        ∀ (C D) (M N : FinBimodCat k C D) (f g : M ⟶ N) (η : f ⟶ g), three η ↔ two f ∧ two g

/-- A symmetric monoidal sub-3-category `S` of the 3-category of finite tensor categories
over `k` is the 3-category `TC_sep` of separable tensor categories when
* its objects are the separable tensor categories over `k`;
* its 1-morphisms from an object `C` to an object `D` are the `C`-`D`-bimodule categories
  that are semisimple (and finite, as all 1-morphisms of the ambient 3-category are);
* its 2-morphisms between two such 1-morphisms are all the bimodule functors;
* its 3-morphisms between two such 2-morphisms are all the transformations of bimodule
  functors.

The identities, the compositions and the symmetric monoidal structure are those of the
ambient 3-category: a sub-3-category contains the unit object and is closed under them.

Convention: the field is not assumed perfect; over a field that is not perfect no category is separable, so no sub-3-category satisfies the condition. The ambient 3-category is that of all finite tensor categories, in which the finite semisimple ones sit with the same identities, compositions and products.

See more: dsps-dualizable-tensor-categories p.57 -/
def IsSeparableSubcategory (S : SubThreeCat k) : Prop :=
  IsSeparableSubcategory.Cells S.obj S.one S.two S.three

end SubThreeCat

end TensorCat
