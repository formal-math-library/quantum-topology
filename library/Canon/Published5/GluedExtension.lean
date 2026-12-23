/-
The graded extension built from extension data.
-/
import Canon.Lemmas.Published5.GluedRigid
import Canon.Lemmas.Published5.SingleMonoidal
import Canon.Lemmas.Published5.UnitAction

/-!
# The glued extension

Extension data of a finite tensor category `C` for a finite group `G` determine a `G`-graded tensor
category whose part of degree one is `C`. Its underlying category is the direct sum of the
components, and its tensor product is given by the products of the data.

## Main definitions

* `Published5.ExtensionData.Glued D`: the underlying category, with its monoidal structure.
* `Published5.ExtensionData.total D`: the same, as a finite tensor category.
* `Published5.ExtensionData.inclusion D`: the embedding of `C`.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]

namespace ExtensionData

variable (D : ExtensionData C G)

variable [Finite G]

/-- The finite tensor category of the graded extension of a fusion category `C` that belongs to
extension data. An object is a family `X` of objects `X g` of the components, which stands for their
direct sum, and `(X ⊗ Y) m` is the direct sum of the products `X g ⊠ Y h` over all `g` and `h` with
`g h = m`. The embedding of `C` is `ExtensionData.inclusion`, and the grading is
`ExtensionData.grading`.

See more: gjs-cyclic-extensions-fusion p.5
See more: egno-tensor-categories p.282 -/
def total (hC : IsFusion k C.carrier) : FinTensorCat.{w, w, w + 1} k where
  carrier := D.Glued
  category := D.category_glued
  isFiniteAbelian := isFiniteAbelian_pi k _ fun g => (D.component g).isFiniteAbelian
  tensor_bilinear :=
    isRightExactBilinear_curriedTensor_of_rigid k D.Glued (D.nonempty_rigidCategory_glued hC)
  rigid := D.nonempty_rigidCategory_glued hC

omit [Finite G] in
/-- The left action of `C` on the part of degree one commutes with the product. -/
def commutingAction :
    letI := D.familyUnit.one.monoidalCategory
    CommutingAction C.carrier (D.component 1).carrier :=
  letI := D.familyUnit.one.monoidalCategory
  letI P := D.product (one_mul 1)
  { iso c X Y := (Functor.LeftLinear.μₗIso (P.functor.functor.flip.obj Y) c X).symm
    iso_left f X Y := δₗ_naturality_left (P.functor.functor.flip.obj Y) f X
    iso_middle c _ _ f Y := δₗ_naturality_right (P.functor.functor.flip.obj Y) c f
    iso_right c X _ _ f := P.isBimoduleBalanced.1 c X f
    assoc_left c d X Y := (δₗ_associativity (P.functor.functor.flip.obj Y) c d X).symm
    assoc_right c X Y Z := (D.assoc _ _ _ _).iso_left c X Y Z
    unit X Y := δₗ_unitality_hom (P.functor.functor.flip.obj Y) X }

omit [Finite G] in
/-- The embedding of `C` in the glued extension, as its part of degree one: an object `c` acts on the
unit object, and the result is placed in degree one.

See more: gjs-cyclic-extensions-fusion p.5 -/
def inclusion : C.carrier ⥤ D.Glued :=
  (MonoidalLeftAction.curriedAction C.carrier (D.component 1).carrier).flip.obj D.unitObj ⋙
    single (fun g => (D.component g).carrier) 1

/-- The embedding of `C` is a monoidal functor. -/
instance monoidal_inclusion : D.inclusion.Monoidal :=
  letI := D.familyUnit.one.monoidalCategory
  letI := D.familyUnit.total.monoidalCategory
  letI := D.commutingAction.unitalTensorator.coreMonoidal.toMonoidal
  letI := D.familyUnit.singleTensorator.coreMonoidal.toMonoidal
  inferInstanceAs ((MonoidalLeftAction.curriedAction C.carrier (D.component 1).carrier).flip.obj
    (𝟙_ _) ⋙ single (fun g => (D.component g).carrier) 1).Monoidal

end ExtensionData

end Published5

end
