import Canon.RingTheory.HopfAlgebra.Dieudonne
import Mathlib.Algebra.Module.Submodule.EqLocus
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Bialgebra.Convolution

noncomputable section

universe u v

open Coalgebra TensorProduct WithConv

namespace BialgHom

variable {R B A : Type*} [CommSemiring R] [Semiring B] [Semiring A] [Bialgebra R B]
  [Bialgebra R A]

/-- The Hopf kernel of a bialgebra map `f : B → A`: the subspace of `b ∈ B` with
`(id ⊗ f)(Δ b) = b ⊗ 1`. For commutative and cocommutative Hopf algebras over a field it is the
underlying space of the kernel `B[f]` of `f` in the abelian category `Hopf_κ`. It is not the
linear kernel of `f`: it always contains `1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.2.6, p. 42.
Catalogue: ht-def-f-divisible-hopf-algebra. -/
def hopfKernel (f : B →ₐc[R] A) : Submodule R B :=
  LinearMap.eqLocus ((f : B →ₗ[R] A).lTensor B ∘ₗ comul) ((TensorProduct.mk R B A).flip 1)

/-- Membership in the Hopf kernel: `b ∈ B[f]` iff `(id ⊗ f)(Δ b) = b ⊗ 1`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.2.6, p. 42.
Catalogue: ht-def-f-divisible-hopf-algebra. -/
@[simp]
lemma mem_hopfKernel {f : B →ₐc[R] A} {b : B} :
    b ∈ f.hopfKernel ↔ (f : B →ₗ[R] A).lTensor B (comul b) = b ⊗ₜ[R] 1 :=
  LinearMap.mem_eqLocus

end BialgHom

namespace Bialgebra

variable (R : Type*) (A : Type*) [CommSemiring R] [CommSemiring A] [Bialgebra R A]
  [IsCocomm R A]

/-- Multiplication by `n` on a commutative, cocommutative bialgebra `A`, the bialgebra map
`[n] : A → A`, `a ↦ a₍₁₎ a₍₂₎ ⋯ a₍ₙ₎`: `n` times the identity in the abelian group
`Hom(A, A)` of `Hopf_κ`, whose law is convolution. So `[0] = η ∘ ε` and `[1] = id`, and on a group
algebra `[n]` sends `g` to `n • g`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 2.2.7, p. 42.
Catalogue: ht-def-p-divisible-hopf-algebra. -/
def nsmulHom (n : ℕ) : A →ₐc[R] A :=
  (toConv (BialgHom.id R A) ^ n).ofConv

end Bialgebra

namespace HopfAlgebra

/-- A commutative, cocommutative Hopf algebra `A` over a field `κ` of characteristic `p` is
*F-divisible* if (a) the relative Frobenius `F : A^(p) → A` is an epimorphism of Hopf algebras
(a surjection), and (b) the kernel `A[F]` of `F` in `Hopf_κ` (the Hopf kernel) is
finite-dimensional over `κ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Definition 2.2.6, p. 42.
Catalogue: ht-def-f-divisible-hopf-algebra. -/
structure IsFDivisible (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (A : Type u)
    [CommRing A] [HopfAlgebra κ A] [IsCocomm κ A] : Prop where
  /-- (a) The relative Frobenius `F : A^(p) → A` is an epimorphism (surjective). -/
  surjective_frobeniusMap : Function.Surjective (frobeniusMap κ p A)
  /-- (b) The kernel `A[F]` of `F` in `Hopf_κ` is finite-dimensional. -/
  finiteDimensional_hopfKernel : FiniteDimensional κ (frobeniusMap κ p A).hopfKernel

/-- A commutative, cocommutative Hopf algebra `A` over a field `κ` is *p-divisible* if (a′) the
Hopf algebra map `[p] : A → A` (multiplication by `p`) is an epimorphism (a surjection), and (b′)
the kernel `A[p]` of `[p]` in `Hopf_κ` (the Hopf kernel) is finite-dimensional over `κ`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Example 2.2.7, p. 42.
Catalogue: ht-def-p-divisible-hopf-algebra. -/
structure IsPDivisible (κ : Type u) [Field κ] (p : ℕ) (A : Type v) [CommRing A] [HopfAlgebra κ A]
    [IsCocomm κ A] : Prop where
  /-- (a′) Multiplication by `p`, `[p] : A → A`, is an epimorphism (surjective). -/
  surjective_nsmulHom : Function.Surjective (Bialgebra.nsmulHom κ A p)
  /-- (b′) The kernel `A[p]` of `[p]` in `Hopf_κ` is finite-dimensional. -/
  finiteDimensional_hopfKernel : FiniteDimensional κ (Bialgebra.nsmulHom κ A p).hopfKernel

end HopfAlgebra
