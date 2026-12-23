import Mathlib.RingTheory.GradedAlgebra.Basic

universe u v

namespace GradedAlgebra

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] (ε : A →ₐ[R] R)

/-- The submonoid `ε⁻¹(1) ⊂ A₀` of the augmented graded algebra `(A, ε)`: the elements of degree
`0` whose augmentation is `1`. It contains `1` and is closed under the product of `A`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.3.1(i).
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 3.1(i).
Catalogue: ht-def-grouplike-algebra. -/
def augmentationFiberOne : Submonoid A where
  carrier := {a | a ∈ 𝒜 0 ∧ ε a = 1}
  one_mem' := ⟨SetLike.GradedOne.one_mem, map_one ε⟩
  mul_mem' {a b} ha hb :=
    ⟨(zero_add 0 : (0 : ℕ) + 0 = 0) ▸ SetLike.GradedMul.mul_mem ha.1 hb.1, by
      rw [map_mul, ha.2, hb.2, one_mul]⟩

/-- An augmented graded algebra `(A, ε)` is *grouplike* if the set `ε⁻¹(1) ⊂ A₀` of degree-`0`
elements with augmentation `1` is a group under the product of `A`: every such element `a` has an
element `b` of degree `0` with augmentation `1` and `a * b = 1`, `b * a = 1`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.3.1(i).
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 3.1(i).
Catalogue: ht-def-grouplike-algebra. -/
def IsGrouplike : Prop :=
  ∀ a ∈ augmentationFiberOne 𝒜 ε, ∃ b ∈ augmentationFiberOne 𝒜 ε, a * b = 1 ∧ b * a = 1

variable {𝒜 ε}

/-- Membership in `ε⁻¹(1) ⊂ A₀` unfolds to degree `0` and augmentation `1`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 21.3.1(i).
See more: May, Bialgebras and Hopf algebras (HopfAll notes), Ch. 2, Definition 3.1(i).
Catalogue: ht-def-grouplike-algebra. -/
@[simp]
theorem mem_augmentationFiberOne {a : A} :
    a ∈ augmentationFiberOne 𝒜 ε ↔ a ∈ 𝒜 0 ∧ ε a = 1 :=
  Iff.rfl

end GradedAlgebra
