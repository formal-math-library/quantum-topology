/-
Tensor categories graded by a group.
-/
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.ObjectProperty.Basic

/-!
# Graded tensor categories

A tensor category graded by a group `G` is a tensor category split as the direct sum of full
subcategories indexed by `G`, in such a way that the tensor product respects the degrees.

## Main definitions

* `TensorCat.GradedTensorCategory k G C`: the structures of `G`-graded tensor category over the
  field `k` on a linear monoidal category `C`.

The splitting alone, on any monoidal preadditive category, is `TensorCat.Grading`, of another
file; the tests of this file pass from the one to the other.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w' w v₁ u₁

/-- A structure of `G`-graded tensor category over the field `k` on the `k`-linear monoidal
category `C`: the category `C` is a tensor category over `k`, and it is split as the direct sum
of full subcategories `C_g`, one for every `g : G`, in such a way that the tensor product of an
object of `C_g` and an object of `C_h` lies in `C_{gh}`.  The objects of `C_g` are those with
`component g`.  That `C` is the direct sum of the `C_g` means three things: every object is a
direct sum of finitely many objects, each of them in some `C_g`; there is no non-zero morphism
from an object of `C_g` to an object of `C_h` when `g ≠ h`; and each `C_g` is closed under
finite direct sums.  A component `C_g` may consist of zero objects only: the grading need not
be faithful.

See more: egno-tensor-categories p.101
Convention: the group `G` is not asked to be finite; direct sums are finite biproducts, given by bilimit bicones, so that each `C_g` contains the zero objects and is closed under isomorphism. -/
structure GradedTensorCategory (k : Type w') [Field k] (G : Type w) [Group G] (C : Type u₁)
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] where
  /-- The category is a tensor category over `k`. -/
  isTensor : IsTensor k C
  /-- The objects of the summand `C_g`. -/
  component : G → ObjectProperty C
  /-- The tensor product of an object of `C_g` and an object of `C_h` lies in `C_{gh}`. -/
  tensor_mem : ∀ {g h : G} {X Y : C}, component g X → component h Y →
    component (g * h) (X ⊗ Y)
  /-- There is no non-zero morphism between objects of different summands. -/
  eq_zero_of_ne : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, component g X → component h Y →
    ∀ f : X ⟶ Y, f = 0
  /-- Every object is a direct sum of finitely many objects of the summands. -/
  exists_decomposition : ∀ X : C, ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → C) (b : Bicone Y),
    (∀ i, component (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)
  /-- Each summand is closed under finite direct sums. -/
  biproduct_mem : ∀ (g : G) {n : ℕ} {Y : Fin n → C} (b : Bicone Y), b.IsBilimit →
    (∀ i, component g (Y i)) → component g b.pt

end TensorCat
