import Canon.TensorCat.Centralizer
import Canon.TensorCat.Witt

/-!
# Witt equivalence of non-degenerate braided fusion categories

Two non-degenerate braided fusion categories `C` and `D` over an algebraically closed field are
Witt equivalent when, for some fusion categories `A₁` and `A₂`, the Deligne products
`C ⊠ Z(A₁)` and `D ⊠ Z(A₂)` with the Drinfeld centres of `A₁` and `A₂` are equivalent as
braided fusion categories.

The relation `TensorCat.IsWittEquivalent` is stated for all braided linear monoidal categories
and does not ask the braidings to be non-degenerate.  The relation of this file is its
restriction to the non-degenerate braided fusion categories, the domain on which the Witt
group is formed.

## Main definitions

* `TensorCat.IsNondegenerateWittEquivalent k C D`: the braided categories `C` and `D` are
  non-degenerate braided fusion categories over `k` that are Witt equivalent.
-/

universe w v u₁ u₂

namespace TensorCat

open CategoryTheory

/-- The braided `k`-linear monoidal categories `C` and `D` over an algebraically closed field
`k` are Witt equivalent non-degenerate braided fusion categories:

* `C` and `D` are non-degenerate: each has trivial Müger centre, that is, every object that
  centralizes all objects is a finite direct sum of copies of the unit object;
* `C` and `D` are Witt equivalent (`TensorCat.IsWittEquivalent`): they are fusion categories,
  and there are fusion categories `A₁` and `A₂` over `k` such that a Deligne product of `C` and
  the Drinfeld centre `Z(A₁)` and a Deligne product of `D` and the Drinfeld centre `Z(A₂)`,
  with the braidings for which their product functors are braided, are braided equivalent.

See more: egno-tensor-categories p.279
See more: egno-tensor-categories p.279
Convention: a braided fusion category is called non-degenerate when its Müger centre is trivial (`TensorCat.HasTrivialMugerCenter`), the criterion of Müger and of Drinfeld, Gelaki, Nikshych and Ostrik for the non-degeneracy of the S-matrix; the common ground field is algebraically closed. -/
def IsNondegenerateWittEquivalent (k : Type w) [Field k] [IsAlgClosed k]
    (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C]
    (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] : Prop :=
  HasTrivialMugerCenter C ∧ HasTrivialMugerCenter D ∧ IsWittEquivalent k C D

end TensorCat
