import Canon.BorderedKnot.SliceAlgebra
import Canon.Published2.BorderedKnot.IdempotentState
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Type `DD` bimodules over the algebras of slices

A type `DD` bimodule over two algebras is a type `D` structure over their tensor product. It is
given here by finitely many generators and the matrix of its map `δ¹`.

## Main definitions

* `Published2.BorderedKnot.DDOperations`: generators, their idempotents and the map `δ¹`.
* `Published2.BorderedKnot.DDOperations.IsDDBimodule`: the conditions of a type `DD` bimodule.
* `Published2.BorderedKnot.canonicalDD`: the canonical type `DD` bimodule.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot SliceAlgebra
open scoped TensorProduct

variable {m k m₂ k₂ m₁ k₁ : ℕ} {S S₂ S₁ : Finset ℕ}

private noncomputable local instance : Algebra SliceField (SliceAlgebra m k S) :=
  Algebra.ofModule (fun r a b => by simp only [mul_def, map_smul, LinearMap.smul_apply])
    fun r a b => by simp only [mul_def, map_smul]

/-- The data of a type `DD` bimodule over `B(m₂, k₂, S₂)` and `B(m₁, k₁, S₁)`, short of its
equations: a finite basis of generators, the idempotent of each in either algebra, and the map `δ¹`.
A type `DD` bimodule is such data `Y` with `Y.IsDDBimodule`.

See more: ozsvath-szabo-kauffman-states-bordered p.16
Convention: auxiliary data with no laws, as `BorderedKnot.DAOperations`; finite dimensional and ungraded. -/
structure DDOperations (m₂ k₂ : ℕ) (S₂ : Finset ℕ) (m₁ k₁ : ℕ) (S₁ : Finset ℕ) : Type 1 where
  /-- The generators. -/
  Gen : Type
  /-- There are finitely many generators. -/
  fintype : Fintype Gen
  /-- The idempotent of a generator in the first algebra. -/
  left : Gen → IdemState m₂ k₂
  /-- The idempotent of a generator in the second algebra. -/
  right : Gen → IdemState m₁ k₁
  /-- At `x` and `y`: the coefficient of `y` in `δ¹ x`. -/
  coefficient : Gen → Gen → SliceAlgebra m₂ k₂ S₂ ⊗[SliceField] SliceAlgebra m₁ k₁ S₁

namespace DDOperations

instance (Y : DDOperations m₂ k₂ S₂ m₁ k₁ S₁) : Fintype Y.Gen := Y.fintype

/-- A left/left type `DD` bimodule, that is, a type `D` structure over the tensor product of the two
algebras: the map `δ¹` is linear over the idempotents and satisfies the structure equation.

See more: ozsvath-szabo-kauffman-states-bordered p.16 -/
structure IsDDBimodule (Y : DDOperations m₂ k₂ S₂ m₁ k₁ S₁) : Prop where
  idempotent_mul_mul_idempotent : ∀ x y, idempotent (Y.left x) ⊗ₜ idempotent (Y.right x) *
    Y.coefficient x y * idempotent (Y.left y) ⊗ₜ idempotent (Y.right y) = Y.coefficient x y
  structure_eq : ∀ x y, differential.rTensor _ (Y.coefficient x y) +
    differential.lTensor _ (Y.coefficient x y) + ∑ z, Y.coefficient x z * Y.coefficient z y = 0

end DDOperations

/-- The canonical type `DD` bimodule over `B(m, k, S)` and `B(m, m + 1 - k, {1, …, m} \ S)`: its
generators are the idempotent states of the first algebra, each paired with the complementary state,
and `δ¹` is the multiplication by
`A = ∑ (L_i ⊗ R_i + R_i ⊗ L_i) + ∑_{i ∈ S} C_i ⊗ U_i + ∑_{i ∉ S} U_i ⊗ C_i`.

See more: ozsvath-szabo-kauffman-states-bordered p.36 -/
noncomputable def canonicalDD (m k : ℕ) (S : Finset ℕ) :
    DDOperations m k S m (m + 1 - k) (Finset.Icc 1 m \ S) where
  Gen := IdemState m k
  fintype := inferInstance
  left := id
  right := complement
  coefficient x y := idempotent x ⊗ₜ idempotent (complement x) *
    (∑ i ∈ Finset.Icc 1 m, (leftShift i ⊗ₜ rightShift i + rightShift i ⊗ₜ leftShift i +
      if i ∈ S then genC i ⊗ₜ varU i else varU i ⊗ₜ genC i)) *
    idempotent y ⊗ₜ idempotent (complement y)

end Published2.BorderedKnot
