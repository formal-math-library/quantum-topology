import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Submodule.Map

/-!
# Periodic lattice chains

Finitely many lattices `Λ₀ ⊆ Λ₁ ⊆ ⋯ ⊆ Λ_(n-1) ⊆ π⁻¹ Λ₀` of a vector space over a local field, with
uniformiser `π`, are continued by their multiples to an infinite chain indexed by the integers. The
stabilisers of such chains are the parahoric subgroups of the general linear group.

## Main definitions

* `Published2.periodicLatticeChain g Λ`: the chain, where `g` is the multiplication by `π⁻¹`.
-/

namespace Published2

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] {n : ℕ} [NeZero n]

/-- The *periodic lattice chain* `(Λ_i)`, with an index `i` for each integer, that continues the `n`
lattices `Λ₀, …, Λ_(n-1)` by their images under the powers of an automorphism `g`:
`Λ_(i + k n) = g ^ k (Λ_i)` for `0 ≤ i < n` and every integer `k`.

See more: clay-harmonic-analysis-trace-formula p.599
Convention: in the source the ground ring is the ring of integers of a local field, the lattices lie in a vector space over the field, and `g` is the multiplication by `π⁻¹`; here they are any submodules of a module with an automorphism. -/
def periodicLatticeChain (g : V ≃ₗ[R] V) (Λ : Fin n → Submodule R V) (i : ℤ) : Submodule R V :=
  (Λ (Fin.ofNat n (i % n).toNat)).map ((g ^ (i / n) : V ≃ₗ[R] V) : V →ₗ[R] V)

end Published2
