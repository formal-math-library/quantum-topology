/-
Tensor categories over a field: finiteness conditions on linear abelian categories,
semisimplicity, multitensor, tensor, multifusion and fusion categories.
-/
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Tensor and fusion categories

The classes of this file are propositions about a category `C` that carries only the
data of a `k`-linear monoidal category: `Category C`, `Preadditive C`, `Linear k C` and
`MonoidalCategory C`. Being abelian, being rigid and the bilinearity of the tensor
product are propositions about these data and are fields of the classes, so that the
classes can be asserted of a category before any of this is known of it.

* `TensorCat.HasFiniteLength X`: the object `X` has a Jordan–Hölder series.
* `TensorCat.IsSemisimpleObject X`, `TensorCat.IsSemisimple C`.
* `TensorCat.IsLocallyFinite k C`, `TensorCat.IsFiniteAbelian k C`.
* `TensorCat.IsMultitensor k C`, `TensorCat.IsTensor k C`,
  `TensorCat.IsMultifusion k C`, `TensorCat.IsFusion k C`.

The field `k` is arbitrary; results that need an algebraically closed field or
characteristic zero assume it where they are stated.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- An object has finite length when it can be built from a zero object in finitely many
steps, each step passing from a subobject `X` of `Y` to `Y` with simple quotient: there
are a monomorphism `i : X ⟶ Y` and a cokernel `p : Y ⟶ Z` of `i` with `Z` simple. Reading
the steps backwards gives a chain `0 = X₀ ⊂ X₁ ⊂ ⋯ ⊂ Xₙ` of subobjects with simple
successive quotients, that is a Jordan–Hölder series.

See more: egno-tensor-categories p.22 -/
inductive HasFiniteLength : C → Prop
  | zero (X : C) (h : IsZero X) : HasFiniteLength X
  | step {X Y Z : C} (i : X ⟶ Y) (p : Y ⟶ Z) (w : i ≫ p = 0) (hi : Mono i)
      (hp : Nonempty (IsColimit (CokernelCofork.ofπ p w))) (hX : HasFiniteLength X)
      (hZ : Simple Z) : HasFiniteLength Y

/-- An object is semisimple when it is a direct sum of finitely many simple objects: some
finite family of simple objects has a biproduct isomorphic to it. The family may be empty, so
zero objects are semisimple. A direct sum of infinitely many simple objects is not counted;
for these see `PrTensor.IsDirectSumOfSimples`.

Convention: a semisimple object is a finite direct sum of simple objects; a direct sum is a bilimit bicone, which in a preadditive category is the same as a finite coproduct.

See more: egno-tensor-categories p.22; dsps-dualizable-tensor-categories p.38 -/
def IsSemisimpleObject : ObjectProperty C := fun X =>
  ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
    (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)

variable (C) in
/-- A category is semisimple when each of its objects is semisimple, that is, a direct sum of
finitely many simple objects. So the category of all vector spaces over a field is not
semisimple in this sense, and the category of those of finite dimension is.

Convention: the direct sums are finite, as for a semisimple object. Outside abelian categories the same condition is kept as a default; the classes below that use this one require abelian.

See more: egno-tensor-categories p.22 -/
class IsSemisimple : Prop where
  isSemisimpleObject (X : C) : IsSemisimpleObject X

end ZeroMorphisms

section Linear

/-- A `k`-linear category is locally finite when it is abelian, its morphism spaces are
finite dimensional over `k`, and each of its objects has finite length. Abelian means
that the given preadditive structure is that of an abelian category.

See more: egno-tensor-categories p.26 -/
class IsLocallyFinite (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] : Prop where
  abelian : ∃ a : Abelian C, a.toPreadditive = ‹Preadditive C›
  finite_hom (X Y : C) : Module.Finite k (X ⟶ Y)
  hasFiniteLength (X : C) : HasFiniteLength X

/-- A `k`-linear abelian category is finite when it is locally finite, has enough
projectives, and has only finitely many simple objects up to isomorphism: some finite
list of simple objects contains an isomorphic copy of every simple object.

See more: egno-tensor-categories p.26 -/
class IsFiniteAbelian (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] : Prop extends IsLocallyFinite k C where
  enoughProjectives : EnoughProjectives C
  finite_simples : ∃ (n : ℕ) (S : Fin n → C),
    (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)

end Linear

section Tensor

/-- A multitensor category over `k`: a locally finite `k`-linear abelian monoidal
category that is rigid (every object has a right and a left dual, stated as the
existence of a rigid structure) and whose tensor product is bilinear on morphisms
(additive and `k`-linear in each variable).

See more: egno-tensor-categories p.82 -/
class IsMultitensor (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop extends IsLocallyFinite k C where
  rigid : Nonempty (RigidCategory C)
  monoidalPreadditiveB : MonoidalPreadditive C
  monoidalLinear : @MonoidalLinear k _ C _ _ _ _ monoidalPreadditiveB

/-- A tensor category over `k`: a multitensor category in which the endomorphisms of the
unit object are the scalars, that is `k → End (𝟙_ C)`, `a ↦ a • 𝟙`, is a bijection.

See more: egno-tensor-categories p.82 -/
class IsTensor (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop extends IsMultitensor k C where
  unit_end : Function.Bijective (algebraMap k (End (𝟙_ C)))

/-- A multifusion category over `k`: a multitensor category that is semisimple and finite,
that is, it has enough projectives and only finitely many simple objects up to isomorphism
(being locally finite is part of being multitensor).

See more: egno-tensor-categories p.82 -/
class IsMultifusion (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop extends IsMultitensor k C, IsSemisimple C where
  enoughProjectives : EnoughProjectives C
  finite_simples : ∃ (n : ℕ) (S : Fin n → C),
    (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)

/-- A multifusion category is a finite abelian category. -/
instance IsMultifusion.toIsFiniteAbelian {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [h : IsMultifusion k C] :
    IsFiniteAbelian k C :=
  { h with }

/-- A fusion category over `k`: a multifusion category in which the endomorphisms of the
unit object are the scalars, that is `k → End (𝟙_ C)`, `a ↦ a • 𝟙`, is a bijection.

See more: egno-tensor-categories p.82 -/
class IsFusion (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop extends IsMultifusion k C where
  unit_end : Function.Bijective (algebraMap k (End (𝟙_ C)))

/-- A fusion category is a tensor category. -/
instance IsFusion.toIsTensor {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [h : IsFusion k C] : IsTensor k C :=
  { h with }

end Tensor

end TensorCat
