/-
Amplified endomorphisms of an algebra and their intertwiners.
-/
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Module

/-!
# Amplified endomorphisms

An endomorphism of an algebra `A` up to amplification is a homomorphism `ρ` from `A` to the
matrices over `A` of some finite size, which need not be unital. In the work of Szlachányi and
Vecsernyés on spin models such a homomorphism is called an amplimorphism. These homomorphisms
present the bimodules over `A` that are finitely generated and projective as right modules. An
intertwiner from `ρ` to `σ` is a matrix `t` with `t ρ(a) = σ(a) t` for all `a`.

The product of amplified endomorphisms is in `Canon.Published2.Sector.Product`, and their monoidal
category in `Canon.Published2.Sector.Monoidal`.

## Main definitions

* `Published2.AmplifiedEnd k A`: the amplified endomorphisms of `A`, an algebra over `k`.
* `Published2.AmplifiedEnd.intertwiners ρ σ`: the space of intertwiners from `ρ` to `σ`.
-/

universe w u

namespace Published2

/-- An **amplified endomorphism**, or **amplimorphism**, of an algebra `A` over a commutative ring
`k`: a finite set of indices and a homomorphism of `k`-algebras, not necessarily unital, from `A` to
the square matrices over `A` with these indices. The value at `1` is an idempotent matrix `p`, and
`ρ` is a unital homomorphism from `A` to the corner `p Mₙ(A) p`.

An endomorphism of `A` is the case of one index and `p = 1`.

See more: standard textbooks
See more: standard notion (amplimorphisms: K. Szlachányi and P. Vecsernyés, Quantum symmetry and braid group statistics in G-spin models, Communications in Mathematical Physics 156)
Convention: the algebra has no involution, whereas the sectors of a factor are classes of homomorphisms that respect the adjoint. -/
structure AmplifiedEnd (k : Type w) [CommRing k] (A : Type u) [Ring A] [Algebra k A] where
  /-- The indices of the rows and columns. -/
  index : Type
  [fintype : Fintype index]
  /-- The homomorphism to the matrices over `A`. -/
  toHom : A →ₙₐ[k] Matrix index index A

namespace AmplifiedEnd

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

instance (ρ : AmplifiedEnd k A) : Fintype ρ.index :=
  ρ.fintype

/-- An amplified endomorphism is used as the function `a ↦ ρ(a)` with values in matrices. -/
instance : CoeFun (AmplifiedEnd k A) fun ρ => A → Matrix ρ.index ρ.index A :=
  ⟨fun ρ => ρ.toHom⟩

/-- The **intertwiners** from `ρ` to `σ`, for amplified endomorphisms `ρ` and `σ` of `A`: the
matrices `t` over `A` with `t ρ(a) = σ(a) t` for all `a` in `A`, and with `σ(1) t = t`. They form
a submodule over `k`. If `σ` is unital, the second condition says nothing.

See more: standard textbooks -/
def intertwiners (ρ σ : AmplifiedEnd k A) : Submodule k (Matrix σ.index ρ.index A) where
  carrier := {t | (∀ a, t * ρ a = σ a * t) ∧ σ 1 * t = t}
  add_mem' hs ht :=
    ⟨fun a => by rw [Matrix.add_mul, Matrix.mul_add, hs.1, ht.1],
      by rw [Matrix.mul_add, hs.2, ht.2]⟩
  zero_mem' := ⟨fun a => by rw [Matrix.zero_mul, Matrix.mul_zero], Matrix.mul_zero _⟩
  smul_mem' c t ht :=
    ⟨fun a => by rw [Matrix.smul_mul, Matrix.mul_smul, ht.1], by rw [Matrix.mul_smul, ht.2]⟩

end AmplifiedEnd

end Published2
