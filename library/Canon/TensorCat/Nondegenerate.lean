import Canon.TensorCat.Basic
import Canon.TensorCat.Pivotal
import Canon.TensorCat.Scalar
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Non-degenerate braided fusion categories

A braided fusion category need not carry a spherical structure, so it has no S-matrix.  Its
substitute is the matrix `S̃`, indexed by the isomorphism classes of simple objects, with the
entries

`s̃_{X,Y} = (Tr₋ ⊗ Tr₊)(c_{Y,X} ∘ c_{X,Y}) / (d₋(X) d₊(Y))`.

Here `ψ_X : X ≅ X^**` are arbitrary isomorphisms of the simple objects with their double
duals, `Tr₊(f) = Tr^L(ψ_X ∘ f)` and `Tr₋(f) = Tr^R(f ∘ ψ_X⁻¹)` are the two traces of an
endomorphism `f` of `X` that they define, and `d_±(X) = Tr_±(id_X)`.  The quotient does not
depend on the isomorphisms `ψ`.  The category is non-degenerate when `S̃` is.

Duals are Mathlib's right duals `Xᘁ`.

## Main definitions

* `TensorCat.rightQuantumTrace a`: the right quantum trace of a morphism `a : X^** ⟶ X`.
* `TensorCat.partialQuantumTrace a g`: the trace of `g : X ⊗ Y ⟶ X ⊗ Y` over the factor `Y`.
* `TensorCat.sTildeOf k ψ_X ψ_Y`: the number `s̃_{X,Y}` computed with given isomorphisms.
* `TensorCat.sTildeMatrix k C`: the matrix `S̃` of a braided fusion category over an
  algebraically closed field.
* `TensorCat.IsNondegenerate k C`: a braided fusion category with non-degenerate `S̃`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

section Traces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The right quantum trace of a morphism `a : X^** ⟶ X` from the double dual of an object:
the composite `𝟙 ⟶ X^* ⊗ X^** ⟶ X^* ⊗ X ⟶ 𝟙` of the coevaluation of `X^*`, the morphism
`a` on the right factor, and the evaluation of `X`. -/
def rightQuantumTrace {X : C} (a : ((Xᘁ : C)ᘁ : C) ⟶ X) : End (𝟙_ C) :=
  η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ a ≫ ε_ X (Xᘁ : C)

/-- The partial trace over the second factor of an endomorphism `g` of `X ⊗ Y`, taken with a
morphism `a : Y ⟶ Y^**`: the composite `X ⟶ X ⊗ Y ⊗ Y^* ⟶ X ⊗ Y ⊗ Y^* ⟶ X ⊗ Y^** ⊗ Y^* ⟶ X`
of the coevaluation of `Y`, the morphism `g` on the first two factors, `a` on the middle
factor, and the evaluation of `Y^*`. -/
def partialQuantumTrace {X Y : C} (a : Y ⟶ ((Yᘁ : C)ᘁ : C)) (g : X ⊗ Y ⟶ X ⊗ Y) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ η_ Y (Yᘁ : C) ≫ (α_ X Y (Yᘁ : C)).inv ≫ (g ≫ X ◁ a) ▷ (Yᘁ : C) ≫
    (α_ X ((Yᘁ : C)ᘁ : C) (Yᘁ : C)).hom ≫ X ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ≫ (ρ_ X).hom

end Traces

/-- The number `s̃_{X,Y}` of two objects of a braided `k`-linear monoidal category with duals,
computed with isomorphisms `ψ_X : X ≅ X^**` and `ψ_Y : Y ≅ Y^**`: the quotient of
`(Tr₋ ⊗ Tr₊)(c_{Y,X} ∘ c_{X,Y})` by `d₋(X) d₊(Y)`.  Here `Tr₊(f) = Tr^L(ψ ∘ f)` is the left
quantum trace and `Tr₋(f) = Tr^R(f ∘ ψ⁻¹)` the right quantum trace, `Tr₋ ⊗ Tr₊` applies
`Tr₋` to the partial trace `id ⊗ Tr₊` over the second factor, and `d_±` are the traces of
identity morphisms.  All traces are read as elements of `k`. -/
noncomputable def sTildeOf (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {X Y : C}
    (ψX : X ≅ ((Xᘁ : C)ᘁ : C)) (ψY : Y ≅ ((Yᘁ : C)ᘁ : C)) : k :=
  endScalar k (rightQuantumTrace
      (ψX.inv ≫ partialQuantumTrace ψY.hom ((β_ X Y).hom ≫ (β_ Y X).hom))) /
    (endScalar k (rightQuantumTrace ψX.inv) * endScalar k (quantumTraceB ψY.hom))

open Classical in
/-- The matrix `S̃` of a braided fusion category `C` over an algebraically closed field `k`,
with its duals: the square matrix indexed by the isomorphism classes of simple objects with
the entries `s̃_{X,Y} = (Tr₋ ⊗ Tr₊)(c_{Y,X} ∘ c_{X,Y}) / (d₋(X) d₊(Y))`, computed on the
representatives of the classes with isomorphisms `ψ_X : X ≅ X^**`.

Convention: the isomorphisms `ψ` are chosen; the entries depend neither on them, as the sources remark, nor on the duals. Three default values `0` lie outside the sources' setting and are not taken in a fusion category: no `ψ` for a representative, a trace that is no unique scalar, division by `0`.

See more: dgno-braided-fusion-i p.13
See more: egno-tensor-categories p.254 -/
noncomputable def sTildeMatrix (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [IsFusion k C] : Matrix (SimpleClass C) (SimpleClass C) k :=
  fun a b =>
    if h : Nonempty (a.out ≅ ((a.outᘁ : C)ᘁ : C)) ∧ Nonempty (b.out ≅ ((b.outᘁ : C)ᘁ : C)) then
      sTildeOf k h.1.some h.2.some
    else 0

/-- A braided `k`-linear monoidal category `C` over an algebraically closed field `k` is a
non-degenerate braided fusion category when it is a fusion category and its matrix `S̃` is
non-degenerate, that is, as a bilinear form it has trivial left and right kernels.

Convention: the category is given without duals; a choice of duals with non-degenerate matrix `S̃` is asked for, and this matrix is the same for every choice. The finiteness of the set of classes of simple objects, which holds in a fusion category, is recorded only to index the matrix.

See more: dgno-braided-fusion-i p.13
See more: egno-tensor-categories p.254 -/
def IsNondegenerate (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  ∃ (_ : IsFusion k C) (_ : RightRigidCategory C) (_ : Finite (SimpleClass C)),
    (sTildeMatrix k C).Nondegenerate

end TensorCat
