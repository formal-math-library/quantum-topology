import Canon.TensorCat.Pivotal
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The S-matrix of a pivotal structure on a braided category

A braided fusion category with a spherical structure `ψ` is pre-modular, and its S-matrix has
the entries `s_{X,Y} = Tr(c_{Y,X} ∘ c_{X,Y})`, the traces for `ψ` of the double braidings of the
simple objects.  `TensorCat.pivotalSMatrix k P` is this matrix for a pivotal structure `P` on a
braided `k`-linear monoidal category with duals; its rows and columns are indexed by
`TensorCat.SimpleClass C`.

The S-matrix of a twist `θ`, `TensorCat.sMatrix k θ`, is the case of the pivotal structure
`u ∘ θ` of the twist, `TensorCat.twistPivotal`; the tests prove this.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The S-matrix of a braided `k`-linear monoidal category with duals and a pivotal structure
`P` (in the source: a braided fusion category with a spherical structure): the square matrix
indexed by the isomorphism classes of simple objects with the entries
`s_{X,Y} = Tr(c_{Y,X} ∘ c_{X,Y})`, the trace for `P` of the double braiding on `X ⊗ Y`, read as
an element of `k`.  The entry of two classes is computed on chosen representatives.

Convention: the entry is `0` when the trace is no unique scalar multiple of the identity of the unit object (never when `End 𝟙 = k`). Fusion and sphericity are not assumed; the trace is the right trace, EGNO's (4.8), which is the left one for a spherical structure. No normalising factor.

See more: egno-tensor-categories p.241
See more: egno-tensor-categories p.241 -/
noncomputable def pivotalSMatrix (P : PivotalCategoryB C) :
    Matrix (SimpleClass C) (SimpleClass C) k :=
  fun a b => endScalar k
    (@PivotalCategoryB.rightTrace C _ _ _ P _ ((β_ a.out b.out).hom ≫ (β_ b.out a.out).hom))

end TensorCat
