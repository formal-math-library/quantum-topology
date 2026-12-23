/-
The group of braided autoequivalences.
-/
import Canon.TensorCat.Picard.BraidedAutGroup
import Mathlib.Algebra.Category.Grp.Basic

/-!
# The group of braided autoequivalences

* `FurtherTheory.BraidedAutGroup k C`: the isomorphism classes of the `k`-linear braided
  autoequivalences of `C`, a group under composition.
-/

universe v u w

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory

variable (k : Type w) [Semiring k] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [Preadditive C] [Linear k C]

/-- The group `Aut^br(C)` of a `k`-linear braided monoidal category `C`: its elements are the
`k`-linear braided autoequivalences of `C` up to monoidal natural isomorphism, and the product
`[F] [G]` is the class of the composite that applies `G` first and then `F`.

See more: bbcw-symmetry-fractionalization-defects p.163
See more: egno-tensor-categories p.280 -/
def BraidedAutGroup : GrpCat :=
  @GrpCat.of (Skeleton (BraidedAutGroupoid k C)) (groupOfIsUnit IsCategoricalGroup.isUnit_skeleton)

end FurtherTheory

end
