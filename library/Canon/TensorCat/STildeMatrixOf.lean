import Canon.TensorCat.Nondegenerate

/-!
# The matrix `S̃` formed with given isomorphisms to the double duals

In a braided fusion category one fixes isomorphisms `ψ_X : X ≅ X^**` of the objects with their
double duals.  They define two traces `Tr₊`, `Tr₋` of endomorphisms and two dimensions
`d₊`, `d₋`, and the matrix `S̃` has the entries

`s̃_{X,Y} = (Tr₋ ⊗ Tr₊)(c_{Y,X} ∘ c_{X,Y}) / (d₋(X) d₊(Y))`

at the classes of simple objects `X` and `Y`.  The entries do not depend on `ψ`.

## Main definitions

* `TensorCat.sTildeMatrixOf k C ψ`: the matrix `S̃` formed with the isomorphisms `ψ`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The matrix `S̃` of a braided `k`-linear monoidal category `C` with duals, formed with
isomorphisms `ψ_X : X ≅ X^**` of the objects with their double duals: the square matrix indexed
by the isomorphism classes of simple objects whose entry at the classes of `X` and `Y` is
`s̃_{X,Y} = (Tr₋ ⊗ Tr₊)(c_{Y,X} ∘ c_{X,Y}) / (d₋(X) d₊(Y))`. Here `c_{Y,X} ∘ c_{X,Y}` is the
double braiding of `X ⊗ Y`, the trace `Tr₊` formed with `ψ_Y` is taken over the factor `Y`, the
trace `Tr₋` formed with `ψ_X` over the factor `X`, and `d₋(X)`, `d₊(Y)` are these traces of the
identity morphisms.

See more: dgno-braided-fusion-i p.13
See more: egno-tensor-categories p.254
See more: dgno-braided-fusion-i p.22
See more: dgno-braided-fusion-i p.13
See more: egno-tensor-categories p.254
Convention: `ψ` is any family of isomorphisms, natural or not; only its values at the representatives of the classes of simple objects enter. The traces are read as elements of `k`; a trace that is no unique scalar is read as `0` and a quotient by `0` is `0`, and neither happens in a braided fusion category over an algebraically closed field. -/
noncomputable def sTildeMatrixOf (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)) : Matrix (SimpleClass C) (SimpleClass C) k :=
  fun a b =>
    endScalar k (rightQuantumTrace ((ψ a.out).inv ≫
        partialQuantumTrace (ψ b.out).hom ((β_ a.out b.out).hom ≫ (β_ b.out a.out).hom))) /
      (endScalar k (rightQuantumTrace (ψ a.out).inv) * endScalar k (quantumTraceB (ψ b.out).hom))

end TensorCat
