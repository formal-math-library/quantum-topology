/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.TriangleRotation
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# The isomorphisms of triangle state spaces of the even permutations

In the state sum of Barrett and Westbury the state space of a triangle with labels `a`, `b`, `c`
is the space `V(a, b, c)` of morphisms `b̂ ⟶ a ⊗ c`, where `x̂` is the dual of `x`.  A morphism
`f : b̂ ⟶ a ⊗ c` can be rotated into a morphism `ĉ ⟶ b ⊗ a`: this is the canonical cyclic map
`V(a, b, c) ⟶ V(b, c, a)`.  The three even permutations of a triple are the powers of the cyclic
permutation `τ (x, y, z) = (y, z, x)`, and the isomorphism `θ(τⁿ)` of the state space `V(a, b, c)`
with the state space of the permuted triple is the `n`-fold cyclic map:
`CategoryTheory.PivotalCategoryB.triangleTheta k n a b c`.
-/

namespace CategoryTheory

open MonoidalCategory

universe w v u

namespace PivotalCategoryB

/-- The triple `(x, y, z)` moved by the `n`-th power of the cyclic permutation `τ`, where
`τ (x, y, z) = (y, z, x)` and `τ² (x, y, z) = (z, x, y)`. -/
def rotateTriple {X : Type*} : Fin 3 → X × X × X → X × X × X
  | 0, t => t
  | 1, t => (t.2.1, t.2.2, t.1)
  | 2, t => (t.2.2, t.1, t.2.1)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

variable (k : Type w) [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The canonical cyclic map `V(a, b, c) ⟶ V(b, c, a)`: it sends `f : b̂ ⟶ a ⊗ c` to the
composite `ĉ ≅ 𝟙 ⊗ ĉ ⟶ (b ⊗ b̂) ⊗ ĉ ≅ b ⊗ (b̂ ⊗ ĉ) ⟶ b ⊗ ((a ⊗ c) ⊗ ĉ) ≅ b ⊗ (a ⊗ (c ⊗ ĉ)) ⟶
b ⊗ (a ⊗ 𝟙) ≅ b ⊗ a` of the coevaluation of `b`, the morphism `f` and the evaluation
`c ⊗ ĉ ⟶ 𝟙`, which is the pivotal isomorphism of `c` followed by the evaluation of `ĉ` and its
dual.  It is linear and bijective. -/
noncomputable def triangleCyclic (a b c : C) :
    ((bᘁ : C) ⟶ a ⊗ c) ≃ₗ[k] ((cᘁ : C) ⟶ b ⊗ a) :=
  LinearEquiv.ofBijective
    { toFun := fun f =>
        (λ_ (cᘁ : C)).inv ≫ η_ b (bᘁ : C) ▷ (cᘁ : C) ≫ (α_ b (bᘁ : C) (cᘁ : C)).hom ≫
          b ◁ (f ▷ (cᘁ : C)) ≫ b ◁ (α_ a c (cᘁ : C)).hom ≫
            b ◁ (a ◁ ((pivotalIso c).hom ▷ (cᘁ : C) ≫ ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C))) ≫
              b ◁ (ρ_ a).hom
      map_add' := fun f g => by
        rw [← triangleRotateEquiv_apply, ← triangleRotateEquiv_apply,
          ← triangleRotateEquiv_apply, triangleRotateEquiv_add]
      map_smul' := fun r f => by
        rw [← triangleRotateEquiv_apply, ← triangleRotateEquiv_apply,
          triangleRotateEquiv_smul, RingHom.id_apply] }
    (by
      convert (triangleRotateEquiv a b c).bijective using 1
      exact funext fun f => (triangleRotateEquiv_apply f).symm)

/-- The isomorphism `θ(σ)` of the state space `V(a, b, c)` of a labelled triangle with the state
space of the triple moved by an even permutation `σ = τⁿ`, where `τ (x, y, z) = (y, z, x)`: the
identity for `σ = 1`; for `σ = τ` the canonical cyclic map `V(a, b, c) ⟶ V(b, c, a)`, which sends
`f : b̂ ⟶ a ⊗ c` to the composite
`ĉ ≅ 𝟙 ⊗ ĉ ⟶ b ⊗ b̂ ⊗ ĉ ⟶ b ⊗ a ⊗ c ⊗ ĉ ⟶ b ⊗ a ⊗ 𝟙 ≅ b ⊗ a` of the coevaluation of `b`, the
morphism `f` and the evaluation `c ⊗ ĉ ⟶ 𝟙`; and for `σ = τ²` the cyclic map applied twice,
`V(a, b, c) ⟶ V(b, c, a) ⟶ V(c, a, b)`.

See more: barrett-westbury-pl-invariants p.12
See more: barrett-westbury-pl-invariants p.11
Convention: the even permutation `τⁿ` is given by `n : Fin 3`, with `τ (x, y, z) = (y, z, x)`. The dual `x̂` is Mathlib's right dual `xᘁ`, `ε(x)` its coevaluation, and `ε̂(x) : x ⊗ x̂ ⟶ 𝟙` the pivotal isomorphism `x ≅ xᘁᘁ` followed by the evaluation of `xᘁ`. Defined in all linear pivotal categories; the source's is spherical. -/
noncomputable def triangleTheta (n : Fin 3) (a b c : C) :
    ((bᘁ : C) ⟶ a ⊗ c) ≃ₗ[k]
      (((rotateTriple n (a, b, c)).2.1ᘁ : C) ⟶
        (rotateTriple n (a, b, c)).1 ⊗ (rotateTriple n (a, b, c)).2.2) :=
  match n with
  | 0 => LinearEquiv.refl k _
  | 1 => triangleCyclic k a b c
  | 2 => (triangleCyclic k a b c).trans (triangleCyclic k b c a)

end PivotalCategoryB

end CategoryTheory
