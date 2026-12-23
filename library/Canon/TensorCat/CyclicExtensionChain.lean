/-
Cyclically nilpotent tensor categories through chains of graded extensions.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.Graded
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Chains of extensions by cyclic groups

A tensor category `C` is cyclically nilpotent when there is a finite chain
`Vec = C₀, C₁, …, C_N = C` in which every `Cᵢ` with `i ≥ 1` is faithfully graded by a cyclic
group with trivial component `Cᵢ₋₁`.  `TensorCat.HasCyclicExtensionChain k C` says that such a
chain exists; the categories of the chain are given up to tensor equivalence, each one being
the component of degree `1` of a faithful grading of the next.

The inductive proposition `TensorCat.IsCyclicallyNilpotent` builds the same chains one step
at a time, from the top; the tests prove that the two agree.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- A tensor category `C` over a field `k` has a chain of extensions by cyclic groups (it is
cyclically nilpotent) when there are a number `n` and `k`-linear monoidal categories
`E 0`, …, `E n` such that `E 0` is tensor equivalent to the category `Vec` of finite
dimensional vector spaces over `k`, `E n` is tensor equivalent to `C`, and for every `i < n`
the category `E (i + 1)` has a faithful grading by a cyclic group whose component of degree
`1`, a full monoidal subcategory of `E (i + 1)`, is tensor equivalent to `E i`.

The categories of the chain lie in the universes of `C`, and the groups in the universe of its
objects.

Convention: the categories of the chain are taken up to tensor equivalence: each one before the last is the component of degree `1`, a tensor subcategory closed under subquotients, of a grading of the next. Steps with the trivial group are allowed and can be left out, so the chain need not increase strictly.

See more: egno-tensor-categories p.103
See more: egno-tensor-categories p.103 -/
def HasCyclicExtensionChain (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] : Prop :=
  ∃ (n : ℕ) (E : ℕ → Type u) (_ : ∀ i, Category.{v} (E i)) (_ : ∀ i, Preadditive (E i))
    (_ : ∀ i, Linear k (E i)) (_ : ∀ i, MonoidalCategory (E i)),
    IsTensorEquivalent k (E 0) (FGModuleCat.{w} k) ∧ IsTensorEquivalent k (E n) C ∧
    ∀ i < n, ∃ (G : Type u) (_ : Group G) (_ : IsCyclic G) (γ : Grading G (E (i + 1))),
      γ.IsFaithful ∧ IsTensorEquivalent k (E i) (γ.component 1).FullSubcategory

end TensorCat
