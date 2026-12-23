/-
Nilpotent and cyclically nilpotent tensor categories.
-/
import Canon.CategoryTheory.Monoidal.Fusion.NilpotentSeries
import Canon.TensorCat.Basic
import Canon.TensorCat.Graded
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Nilpotent and cyclically nilpotent tensor categories

The adjoint subcategory of a tensor category is the least tensor subcategory that contains
`X ⊗ X*` for every simple object `X`. Forming it again and again gives the upper central series
`C = C⁽⁰⁾ ⊇ C⁽¹⁾ ⊇ C⁽²⁾ ⊇ ⋯`, and the tensor category `C` is nilpotent when this series reaches
the trivial tensor subcategory `Vec` of the finite direct sums of copies of the unit object.

A tensor category is cyclically nilpotent when it is reached from the category of finite
dimensional vector spaces by finitely many extensions by cyclic groups, each step being a
faithful grading whose component of degree `1` is the previous category. The groups are not
asked to be finite; a group that grades a fusion category faithfully is finite.

* `TensorCat.IsNilpotent k C`
* `TensorCat.IsCyclicallyNilpotent k C`

Both are propositions about a `k`-linear monoidal category `C`; the category of finite
dimensional vector spaces over `k` is Mathlib's `FGModuleCat k`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A `k`-linear monoidal category `C` is nilpotent when it is a tensor category over `k`
whose upper central series `C = C⁽⁰⁾ ⊇ C⁽¹⁾ ⊇ C⁽²⁾ ⊇ ⋯`, in which every term is the adjoint
subcategory of the term before it, reaches the trivial tensor subcategory `Vec`: for some `n` the
objects of `C⁽ⁿ⁾` are exactly the finite direct sums of copies of the unit object.

Convention: the series is formed with some structure of an abelian category and some duals on `C`; whether it reaches `Vec` does not depend on this choice. The source defines the adjoint subcategory for semisimple `C`; for other `C` the terms here need not be closed under extensions, so that Remark 4.14.15 holds.

See more: egno-tensor-categories p.102; eno-weakly-group-theoretical p.1; egno-tensor-categories p.103 -/
def IsNilpotent (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  IsTensor k C ∧ ∃ (a : Abelian C) (_ : RigidCategory C),
    a.toPreadditive = ‹Preadditive C› ∧ IsUpperCentralNilpotent C

/-- A `k`-linear monoidal category `C` is cyclically nilpotent when it is obtained from
the category `Vec` of finite dimensional vector spaces over `k` by a finite sequence of
extensions by cyclic groups: either `C` is tensor equivalent to `Vec`, or `C` has a
faithful grading by a cyclic group `G`, finite or infinite, whose component of degree `1`
is tensor equivalent to a cyclically nilpotent category `D`.

Convention: `C` need not be a tensor category; if it is one, so is every category of the sequence. The category `D` is taken in the universes of `C` and the group `G` in the universe of the objects of `C`: the trivial component is such a category, and every group that grades `C` faithfully has a copy there.

See more: eno-weakly-group-theoretical p.1; egno-tensor-categories p.103 -/
inductive IsCyclicallyNilpotent (k : Type w) [Field k] :
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C], Prop
  | vec (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      (h : IsTensorEquivalent k C (FGModuleCat.{w} k)) : IsCyclicallyNilpotent k C
  | extension (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
      [MonoidalCategory C]
      (D : Type u) [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
      (G : Type u) [Group G] [IsCyclic G] (γ : Grading G C) (hγ : γ.IsFaithful)
      (hD : IsTensorEquivalent k D (γ.component 1).FullSubcategory)
      (h : IsCyclicallyNilpotent k D) : IsCyclicallyNilpotent k C

end TensorCat
