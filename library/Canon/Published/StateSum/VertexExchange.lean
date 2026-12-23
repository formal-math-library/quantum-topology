/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.TensorCat.TrianglePairing
import Canon.TensorCat.TrianglePermutation
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The exchange of two vertices of a labelled triangle

In the state sum of Barrett and Westbury the state space of the triangle `(012)` whose edges `(12)`,
`(02)`, `(01)` carry the labels `a`, `b̂`, `c` is the space `V(a, b, c)` of morphisms `b̂ ⟶ a ⊗ c`.
An even permutation of the vertices gives an isomorphism of such spaces, which is
`CategoryTheory.PivotalCategoryB.triangleTheta`.  An odd permutation exchanges two of the vertices.
It reverses the orientation of the triangle, and it gives a pairing of `V(a, b, c)` with the state
space of the triangle in the new order of its vertices; in a non-degenerate category this is an
isomorphism with the dual of that space.  Isomorphisms and pairings together are the symmetry of the
state spaces under all permutations of the vertices, on which the symmetry of the partition function
of a tetrahedron rests.

## Main definition

* `Published.StateSum.exchangePairing`: the pairing of the state spaces of an odd permutation.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB

universe w v u

namespace Published.StateSum

/-- The triple `(x₀, x₁, x₂)` after the exchange of two entries; the entry `xᵢ` is kept. -/
def exchangeTriple {X : Type*} : Fin 3 → X × X × X → X × X × X
  | 0, t => (t.1, t.2.2, t.2.1)
  | 1, t => (t.2.2, t.2.1, t.1)
  | 2, t => (t.2.1, t.1, t.2.2)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (k : Type w) [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The canonical pairing of `V(a, b, c)` and `V(ĉ, b̂, â)` as a bilinear map: `f` and `g` have the
pairing of `f : b̂ ⟶ a ⊗ c` and `b ≅ b̂̂ ⟶ ĉ ⊗ â`. -/
noncomputable def canonicalPairing (a b c : C) :
    ((bᘁ : C) ⟶ a ⊗ c) →ₗ[k] (((bᘁ : C)ᘁ : C) ⟶ (cᘁ : C) ⊗ (aᘁ : C)) →ₗ[k] End (𝟙_ C) :=
  LinearMap.mk₂ k (fun f g => trianglePairing f ((pivotalIso b).hom ≫ g))
    (by simp [trianglePairing, Preadditive.comp_add, leftTrace_add])
    (by simp [trianglePairing, Linear.comp_smul, leftTrace_smul])
    (by simp [trianglePairing, rightAdjointMate_add, leftTrace_add])
    (by simp [trianglePairing, rightAdjointMate_smul, leftTrace_smul])

/-- The pairing `⟨-, -⟩_σ` of the state spaces `V(a, b, c)` and `V(σ(â, b̂, ĉ))` of a labelled
triangle, for an odd permutation `σ`: the exchange of two entries of a triple, which keeps the
entry of position `i`.

For `σ(a, b, c) = (c, b, a)` it is the canonical pairing of `V(a, b, c)` and `V(ĉ, b̂, â)`.  For
the two other odd permutations it is the canonical pairing of `f` and `θ(ρ) g`, where `θ(ρ)` is the
isomorphism of state spaces of the even permutation `ρ` that moves `σ(â, b̂, ĉ)` to `(ĉ, b̂, â)`.
As a map from `V(a, b, c)` to the dual of `V(σ(â, b̂, ĉ))` the pairing is the map `θ(σ)`, by which
the exchange of the two vertices of the edge `∂ᵢ` of the triangle acts on the state spaces.

See more: barrett-westbury-pl-invariants p.12 ; barrett-westbury-pl-invariants p.14
Convention: `i : Fin 3` is the position that the odd permutation keeps. The dual `x̂` is Mathlib's `xᘁ`; `x ≅ xᘁᘁ` is the pivotal isomorphism, an equality in the source; values are endomorphisms of the unit object, the source's scalars. Any linear pivotal category; the source's is spherical and non-degenerate. -/
noncomputable def exchangePairing (i : Fin 3) (a b c : C) :
    ((bᘁ : C) ⟶ a ⊗ c) →ₗ[k]
      (((exchangeTriple i ((aᘁ : C), (bᘁ : C), (cᘁ : C))).2.1ᘁ : C) ⟶
        (exchangeTriple i ((aᘁ : C), (bᘁ : C), (cᘁ : C))).1 ⊗
          (exchangeTriple i ((aᘁ : C), (bᘁ : C), (cᘁ : C))).2.2) →ₗ[k] End (𝟙_ C) :=
  match i with
  | 0 => (canonicalPairing k a b c).compl₂
      (triangleTheta k 1 (aᘁ : C) (cᘁ : C) (bᘁ : C)).toLinearMap
  | 1 => canonicalPairing k a b c
  | 2 => (canonicalPairing k a b c).compl₂
      (triangleTheta k 2 (bᘁ : C) (aᘁ : C) (cᘁ : C)).toLinearMap

end Published.StateSum
