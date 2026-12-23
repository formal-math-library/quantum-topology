import Canon.TensorCat.Nondegenerate
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Data.Fintype.Defs

/-!
# Non-degenerate braided fusion categories: invertibility of the matrix `S̃`

The matrix `S̃` of a braided fusion category is indexed by the isomorphism classes of simple
objects and has the entries `s̃_{X,Y} = (Tr₋ ⊗ Tr₊)(c_{Y,X} ∘ c_{X,Y}) / (d₋(X) d₊(Y))`; it is
`TensorCat.sTildeMatrix k C`.  The category is non-degenerate when this matrix is invertible.

## Main definition

* `BraidedFusion.IsNondegenerate k C`: the braided fusion category `C` over `k` is
  non-degenerate.
-/

universe w v u

namespace BraidedFusion

open CategoryTheory MonoidalCategory TensorCat

open Classical in
/-- A braided fusion category `C` over an algebraically closed field `k`, with its duals, is
non-degenerate when its matrix `S̃ = (s̃_{X,Y})`, with `X` and `Y` running over the isomorphism
classes of simple objects, is a non-degenerate matrix, which means that `S̃` is invertible: the
classes are finitely many and `S̃` is a unit of the ring of square matrices over `k` indexed by
them.

Convention: the duals are given with the category; the matrix `S̃`, and with it the notion, is the same for every choice of the duals.

See more: dgno-braided-fusion-i p.13
See more: egno-tensor-categories p.254
See more: dgno-braided-fusion-i p.13
See more: egno-tensor-categories p.254 -/
def IsNondegenerate (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [IsFusion k C] : Prop :=
  ∃ _ : Fintype (SimpleClass C), IsUnit (sTildeMatrix k C)

end BraidedFusion
