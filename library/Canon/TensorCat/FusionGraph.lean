import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Preadditive.HomOrthogonal
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The fusion graph of an object on a module category

An object `X` of a monoidal category `C` that acts linearly on a semisimple linear category `M`
with split simple objects acts on the Grothendieck group of `M`, which is free on the classes of
simple objects. The matrix of this action is the fusion graph: the multiplicity of `L'` in
`X ⊙ L`, which is `dim Hom(X ⊙ L, L')`, is the number of edges from `L` to `L'`.

## Main definitions

* `TensorCat.IsFusionGraph k M X A`: the table of edge numbers `A` is the fusion graph of `X`.
-/

universe w v₁ u₁ v₂ u₂ z

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

/-- The table `A` on a type `V` is the fusion graph of the object `X` on the module category `M`,
that is, the matrix by which `X` acts on the Grothendieck group of `M` in the basis of simple
objects: `M` is semisimple, `X ⊙ₗ ·` is additive and `k`-linear, `L : V → M` lists the simple
objects, one in each isomorphism class, with `Hom(L v, L w)` zero for `v ≠ w` and the scalars for
`v = w`, and `A v w` is the multiplicity of `L w` in `X ⊙ₗ L v`, the number of edges from `v` to
`w` (of loops at `v`, when `w = v`), which here is the dimension of `Hom(X ⊙ₗ L v, L w)`.

Convention: a table indexed by class representatives, so determined up to permutation; `M` is semisimple with split simples, as over the source's algebraically closed field; symmetry of the table, which holds for self-dual `X`, is not assumed.

See more: ostrik-module-categories-weak p.21 -/
def IsFusionGraph (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    (X : C) {V : Type z} (A : V → V → ℕ) : Prop :=
  IsSemisimple M ∧ (actionLeft M X).Additive ∧ (actionLeft M X).Linear k ∧
  ∃ L : V → M, (∀ v, Simple (L v)) ∧
    (∀ v w, Nonempty (L v ≅ L w) → v = w) ∧
    (∀ m : M, Simple m → ∃ v, Nonempty (m ≅ L v)) ∧
    (HomOrthogonal L ∧ ∀ v, Module.finrank k (L v ⟶ L v) = 1) ∧
    ∀ v w, Module.finrank k (X ⊙ₗ L v ⟶ L w) = A v w

end TensorCat
