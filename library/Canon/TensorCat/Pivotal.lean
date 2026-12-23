import Canon.TensorCat.Scalar
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Pivotal and spherical categories

A pivotal structure on a right rigid monoidal category is a monoidal natural isomorphism from
the identity functor to the double (right) dual functor. It gives every endomorphism a left
and a right trace with values in the endomorphisms of the unit object; the category is
spherical when the two traces agree on every endomorphism.

The duals are Mathlib's right duals `Xᘁ`, with coevaluation `η_ X Xᘁ : 𝟙_ C ⟶ X ⊗ Xᘁ` and
evaluation `ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙_ C`.

Without any pivotal structure, a morphism from an object to its double dual has a quantum
trace, `CategoryTheory.quantumTraceB`. When the endomorphisms of the unit object are the scalars
of a ground field `k`, traces and dimensions are elements of `k`:
`CategoryTheory.PivotalCategoryB.scalarTrace` and `CategoryTheory.PivotalCategoryB.scalarDim`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The canonical comparison morphism `(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ` of double right duals: the mate
of the inverse of `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, followed by `(Yᘁ ⊗ Xᘁ)ᘁ ≅ Xᘁᘁ ⊗ Yᘁᘁ`. -/
def doubleDualTensorHom (X Y : C) :
    (((X ⊗ Y)ᘁ : C)ᘁ : C) ⟶ ((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C) :=
  rightAdjointMate (rightDualTensorIso X Y).inv ≫ (rightDualTensorIso (Yᘁ : C) (Xᘁ : C)).hom

/-- The quantum trace of a morphism `a : X ⟶ Xᘁᘁ` from an object to its double dual: the
composite `𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙` of the coevaluation of `X`, the morphism `a` on the left
factor, and the evaluation of `Xᘁ`. No pivotal structure is involved. This is the left quantum
trace of Etingof, Gelaki, Nikshych and Ostrik, formula (4.8), the dual being Mathlib's right
dual; in a pivotal category the right trace of an endomorphism `f` is the quantum trace of `f`
followed by the pivotal isomorphism. -/
def quantumTraceB {X : C} (a : X ⟶ ((Xᘁ : C)ᘁ : C)) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (Xᘁ : C) ≫ a ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)

variable (C) in
/-- A pivotal category: a right rigid monoidal category with isomorphisms `X ≅ Xᘁᘁ`, natural in
`X` and compatible with the tensor product through the canonical comparison of double duals.

See more: egno-tensor-categories p.91
See more: barrett-westbury-pl-invariants p.5
Convention: duals are Mathlib's right duals (EGNO's left duals); the strict duality of Barrett and Westbury is relaxed to the isomorphism of monoidal functors of EGNO Definition 4.7.7. -/
class PivotalCategoryB where
  /-- The pivotal isomorphism from an object to its double dual. -/
  pivotalIso (X : C) : X ≅ ((Xᘁ : C)ᘁ : C)
  /-- The pivotal isomorphism is natural. -/
  pivotalIso_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (pivotalIso Y).hom = (pivotalIso X).hom ≫ rightAdjointMate (rightAdjointMate f)
  pivotalIso_tensor : ∀ X Y : C,
    (pivotalIso (X ⊗ Y)).hom ≫ doubleDualTensorHom X Y =
      (pivotalIso X).hom ⊗ₘ (pivotalIso Y).hom

namespace PivotalCategoryB

variable [PivotalCategoryB C]

/-- The left trace of an endomorphism `f` of `X` in a pivotal category: the composite
`𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ≅ Xᘁ ⊗ X ⟶ Xᘁ ⊗ X ⟶ 𝟙` of the coevaluation of `Xᘁ`, the inverse pivotal
isomorphism, `f` on the right factor, and the evaluation of `X`.

See more: barrett-westbury-pl-invariants p.5
Convention: the left trace closes the strand on the left, with the dual as left tensor factor, as in Barrett and Westbury Definition 2.4; this is the trace that EGNO (4.9) calls right. -/
def leftTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((pivotalIso X).inv ≫ f) ≫ ε_ X (Xᘁ : C)

/-- The right trace of an endomorphism `f` of `X` in a pivotal category: the composite
`𝟙 ⟶ X ⊗ Xᘁ ⟶ X ⊗ Xᘁ ≅ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙` of the coevaluation of `X`, `f` on the left factor, the
pivotal isomorphism, and the evaluation of `Xᘁ`.

See more: barrett-westbury-pl-invariants p.5
Convention: the right trace closes the strand on the right, with the dual as right tensor factor, as in Barrett and Westbury Definition 2.4; this is the trace that EGNO (4.8) calls left. -/
def rightTrace {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (Xᘁ : C) ≫ (f ≫ (pivotalIso X).hom) ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)

/-- The (quantum) dimension of an object of a pivotal category: the left trace of its identity.

See more: geer-patureau-virelizier-traces-ideals p.4
See more: barrett-westbury-pl-invariants p.6
Convention: this is the left dimension `dim_l` of Geer, Patureau-Mirand and Virelizier, the left trace of the identity; Barrett and Westbury define it so in spherical categories, where it equals the right dimension, which is the dimension of EGNO Definition 4.7.11. -/
def dim (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  leftTrace (𝟙 X)

end PivotalCategoryB

variable (C) in
/-- A pivotal category is spherical when the left and the right trace of every endomorphism
agree.

See more: barrett-westbury-pl-invariants p.6
See more: geer-patureau-virelizier-traces-ideals p.5
Convention: the condition is on the traces of all endomorphisms, as in Barrett and Westbury Definition 2.5; EGNO Definition 4.7.14 asks only that every object and its dual have the same dimension, and EGNO Theorem 4.7.15 derives this condition from that one in a tensor category. -/
class IsSpherical [PivotalCategoryB C] : Prop where
  leftTrace_eq_rightTrace : ∀ {X : C} (f : X ⟶ X),
    PivotalCategoryB.leftTrace f = PivotalCategoryB.rightTrace f

namespace PivotalCategoryB

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [PivotalCategoryB C]

/-- The scalar of the left trace of an endomorphism in a `k`-linear pivotal category: the
`a : k` with `leftTrace f = a • 𝟙`, and `0` when there is no such `a` or more than one. When the
endomorphisms of the unit object are the scalars of `k`, this is the left trace as an element
of `k`. -/
noncomputable def scalarTrace {X : C} (f : X ⟶ X) : k :=
  TensorCat.endScalar k (leftTrace f)

/-- The scalar of the dimension of an object of a `k`-linear pivotal category: the `a : k`
with `dim X = a • 𝟙`, and `0` when there is no such `a` or more than one. When the endomorphisms
of the unit object are the scalars of `k`, this is the dimension as an element of `k`. -/
noncomputable def scalarDim (X : C) : k :=
  TensorCat.endScalar k (dim X)

end PivotalCategoryB

end CategoryTheory
