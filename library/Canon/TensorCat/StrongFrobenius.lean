/-
The strong Frobenius property of a fusion category.
-/
import Canon.TensorCat.FPdim
import Canon.TensorCat.ModuleCategory

/-!
# The strong Frobenius property

* `TensorCat.IsIndecomposableAction C M`: the module category `M` over `C` is not zero and is
  not the direct sum of two module subcategories that are both not zero.
* `TensorCat.IsNormalizedFPdim k C M d`: the real-valued function `d` on the objects of a
  module category `M` over a fusion category `C` is a Frobenius–Perron dimension, with the
  squares of its values on the classes of simple objects adding up to `FPdim(C)`.
* `CategoryTheory.HasStrongFrobeniusProperty k C`: for each indecomposable module category
  over the fusion category `C` and each simple object `m` of it, `FPdim(C)` divided by the
  normalised dimension of `m` is an algebraic integer.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

/-- A module category `M` over a monoidal category `C` is **indecomposable** when it has an
object that is not zero and it is not the direct sum of two module subcategories that are both
not zero.

A decomposition of `M` as a direct sum is given by two classes `P` and `Q` of objects of `M`,
each carried into itself by the action of every object of `C`, such that every object of `M`
is the direct sum of an object of `P` and an object of `Q`, and such that every morphism
between an object of `P` and an object of `Q`, in either direction, is zero. For such a pair
every object of `P` is a zero object or every object of `Q` is a zero object. -/
def IsIndecomposableAction (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂)
    [Category.{v₂} M] [Preadditive M] [MonoidalLeftAction C M] : Prop :=
  (∃ m : M, ¬ IsZero m) ∧
    ∀ P Q : ObjectProperty M,
      (∀ (X : C) (m : M), P m → P (X ⊙ₗ m)) →
      (∀ (X : C) (m : M), Q m → Q (X ⊙ₗ m)) →
      (∀ m : M, ∃ (p q : M) (b : BinaryBicone p q),
        P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (m ≅ b.pt)) →
      (∀ p q : M, P p → Q q → ∀ f : p ⟶ q, f = 0) →
      (∀ p q : M, P p → Q q → ∀ f : q ⟶ p, f = 0) →
      (∀ m : M, P m → IsZero m) ∨ ∀ m : M, Q m → IsZero m

/-- The function `d` on the objects of a module category `M` over a fusion category `C` is a
**Frobenius–Perron dimension normalised to `FPdim(C)`**:

* `d` is positive on simple objects;
* `d` is additive: its value at a direct sum of finitely many objects is the sum of its values
  at the summands (so it vanishes at zero objects and is the same at isomorphic objects);
* `d (X ⊙ₗ m) = FPdim X * d m` for every object `X` of `C` and every object `m` of `M`;
* the squares of the values of `d` at the simple objects of `M`, one for each isomorphism
  class, add up to `FPdimCat k C`, the Frobenius–Perron dimension of `C`. The sum is a
  finite sum when `M` has finitely many classes of simple objects; for infinitely many
  classes the sum `∑ᶠ` is `0`, so that no function is normalised. -/
def IsNormalizedFPdim (k : Type w) [Field k] [IsAlgClosed k] (C : Type u₁)
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [MonoidalLeftAction C M] (d : M → ℝ) :
    Prop :=
  (∀ m : M, Simple m → 0 < d m) ∧
    (∀ (n : ℕ) (S : Fin n → M) (b : Bicone S), b.IsBilimit → d b.pt = ∑ i, d (S i)) ∧
    (∀ (X : C) (m : M), d (X ⊙ₗ m) = FPdim X * d m) ∧
    ∑ᶠ a : SimpleClass M, d a.out ^ 2 = FPdimCat k C

end TensorCat

namespace CategoryTheory

open MonoidalCategory TensorCat

universe w v₁ u₁ v₂ u₂

/-- A fusion category `C` has the **strong Frobenius property** when, for every indecomposable
module category `M` over `C` and every simple object `m` of `M`, the quotient
`FPdim(C) / FPdim(m)` is an algebraic integer. Here `FPdim(C)` is `TensorCat.FPdimCat k C`,
and the Frobenius–Perron dimensions of the objects of `M` are normalised so that the
Frobenius–Perron dimension of `M`, the sum of the squares of the dimensions of its simple
objects, is `FPdim(C)`: `FPdim(m)` is `d m` for a function `d` on the objects of `M` with
`TensorCat.IsNormalizedFPdim k C M d`, and the condition is asked of every such function.

See more: eno-weakly-group-theoretical p.2
See more: eno-weakly-group-theoretical p.2
Convention: the ground field `k` is algebraically closed and a module category is finite semisimple, as for the source's fusion categories: `M` is a module category in the sense of `TensorCat.IsModuleCategory`, semisimple, with finitely many isomorphism classes of simple objects; it ranges over the categories in the universe levels of `C`, so that `C` over itself is always among them. -/
def HasStrongFrobeniusProperty (k : Type w) [Field k] [IsAlgClosed k] (C : Type u₁)
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] : Prop :=
  ∀ (M : Type u₁) [Category.{v₁} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsModuleCategory k C M] [IsSemisimple M] [Finite (SimpleClass M)],
    IsIndecomposableAction C M → ∀ d : M → ℝ, IsNormalizedFPdim k C M d →
      ∀ m : M, Simple m → _root_.IsIntegral ℤ (FPdimCat k C / d m)

end CategoryTheory
