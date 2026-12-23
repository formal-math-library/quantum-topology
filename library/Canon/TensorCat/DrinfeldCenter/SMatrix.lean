import Canon.TensorCat.DrinfeldCenter.InducedPivotal
import Canon.TensorCat.Simples
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The S-matrix of the quantum double of a spherical fusion category

Let `C` be a spherical fusion category over a field `k`.  Its quantum double, the Drinfeld
centre of `C`, is a braided category with the braiding `c_{(X, e_X), (Y, e_Y)} = e_X(Y)`, and it
inherits duals and a spherical structure from `C`.  The S-matrix of the quantum double is
indexed by the isomorphism classes of its simple objects; the entry of two of them is the value
of the Hopf link coloured by them: the trace of their double braiding, an endomorphism of the
unit object, read as an element of `k`.

## Main definitions

* `TensorCat.DrinfeldCenter.sMatrix k C`: the S-matrix of the Drinfeld centre of `C`.
-/

universe w v u

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

/-- The S-matrix of the quantum double `Z₁(C)`, the Drinfeld centre, of a spherical fusion
category `C` over a field `k`: the square matrix indexed by the isomorphism classes of simple
objects of the centre whose entry at the classes of `X` and `Y` is the trace of the double
braiding `c_{X,Y} ∘ c_{Y,X}`, an endomorphism of `Y ⊗ X`, read as an element of `k`.  The braiding
of the centre is given by the half-braidings, and the trace is that of the pivotal structure
which the centre inherits from `C`, the induced pivotal structure
`TensorCat.DrinfeldCenter.inducedPivotal`, with the duals of the centre lying over those of
`C`: both strands of the double braiding are closed off with the evaluations and
coevaluations of the centre.  The entry of two classes is computed on chosen representatives.

See more: muger-subfactors-categories-ii p.34
See more: muger-subfactors-categories-ii p.34
Convention: no normalising factor. Of the source's hypotheses, `C` spherical is kept and `C` fusion is dropped. The trace is written as the left trace of the pivotal structure of the centre, which is its right trace because `C` is spherical. An entry is the default `0` when the trace is not a unique scalar multiple of the identity of the unit object, which does not happen when `End 𝟙 = k`. -/
noncomputable def sMatrix (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] :
    Matrix (SimpleClass (DrinfeldCenter C)) (SimpleClass (DrinfeldCenter C)) k :=
  letI := inducedPivotal C
  fun a b =>
    endScalar k (PivotalCategoryB.leftTrace ((β_ b.out a.out).hom ≫ (β_ a.out b.out).hom))

end DrinfeldCenter

end TensorCat
