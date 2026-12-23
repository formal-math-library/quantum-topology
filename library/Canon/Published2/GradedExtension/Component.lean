/-
The components of a graded extension as bimodule categories.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Component

/-!
# The components of a graded extension

An extension `D` of a fusion category `C` by a group `G` is the direct sum of its components `D_g`.
The tensor product of an object of degree one and an object of degree `g` has degree `g`, in both
orders, so `C`, which is the component of degree one, acts on every component from both sides.

## Main definitions

* `Published2.GradedExtension.component E g`: the component of degree `g` of the extension `E`, as a
  bimodule category.
* `Published2.GradedExtension.inclusion E g`: its inclusion in the extension.
-/

noncomputable section

universe w t

namespace Published2.GradedExtension

open CategoryTheory TensorCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]

/-- The **component of degree `g`** of an extension `D` of the fusion category `C` by the group `G`,
as a finite bimodule category over `C`: the full subcategory `D_g` of the objects of degree `g`, on
which `C` acts by the tensor products `ι c ⊗ x` and `x ⊗ ι c`, where `ι` is the identification of
`C` with `D_1`.

See more: jones-morrison-nikshych-rowell-g-crossed p.9; jones-morrison-nikshych-rowell-g-crossed p.6; entries p.13390; entries p.13992 -/
def component (E : TensorCat.GradedExtension C G) (g : G) : FinBimodCat k C C where
  carrier := (E.grading.component g).FullSubcategory
  leftAction := E.componentLeftAction g
  rightAction := E.componentRightAction g
  bimodule := E.componentBimoduleCategory g
  isFiniteAbelian := E.isFiniteAbelian_component g
  leftAction_bilinear := (E.component g).leftAction_bilinear
  rightAction_bilinear := (E.component g).rightAction_bilinear

/-- The **inclusion** of the component `D_g` in the extension `D`.

See more: jones-morrison-nikshych-rowell-g-crossed p.9; jones-morrison-nikshych-rowell-g-crossed p.6; entries p.13390; entries p.13992
Convention: the component is a full subcategory of the extension. -/
def inclusion (E : TensorCat.GradedExtension C G) (g : G) :
    (component E g).carrier ⥤ E.total.carrier :=
  (E.grading.component g).ι

end Published2.GradedExtension
