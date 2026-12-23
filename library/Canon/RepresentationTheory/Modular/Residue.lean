/-
The residue of a weight at a root, for a structural homomorphism of the torus part.
-/
import Canon.Lemmas.RootSystem.Symmetrizer
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The residue of a weight at a root

Let `P` be a root pairing over `ℤ` with weights `M` and coweights `N`, and let `b` be a base of
`P`. Andersen, Jantzen and Soergel treat two algebras side by side, each with a torus part `U⁰`:

* the enveloping algebra of a Lie algebra in characteristic `p`, where `U⁰` is the symmetric
  algebra of the Cartan subalgebra `𝔥 = k ⊗ N` and contains the elements `H_β = 1 ⊗ β^∨`;
* a quantum group at a root of unity `ζ`, where `U⁰` is the algebra of Laurent polynomials in
  the `K_α`, that is the group algebra of the root lattice, with basis elements `K_β`.

For a field `F` over `k` with an algebra homomorphism `π : U⁰ → F` in either case,
`RootPairing.Base.IsResidue` says when an integer is the residue `n_β(μ)` of a weight `μ` at a
root `β`.
-/

open scoped TensorProduct

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The element `H_β = 1 ⊗ β^∨` of the symmetric algebra of `𝔥 = k ⊗ N`. -/
noncomputable def cartanElement (P : RootPairing ι ℤ M N) (k : Type*) [Field k] (β : ι) :
    SymmetricAlgebra k (k ⊗[ℤ] N) :=
  SymmetricAlgebra.ι k (k ⊗[ℤ] N) (1 ⊗ₜ[ℤ] P.coroot β)

/-- The element `K_β` of the group algebra of the root lattice: the basis element at `β`, so
that `K_β = K_γ K_δ` when `β = γ + δ`. -/
noncomputable def torusElement (P : RootPairing ι ℤ M N) (k : Type*) [Field k] (β : ι) :
    AddMonoidAlgebra k (P.rootSpan ℤ) :=
  AddMonoidAlgebra.single (P.rootSpanMem ℤ β) 1

namespace Base

variable {P : RootPairing ι ℤ M N} [Fintype ι] (b : P.Base)

open scoped Classical in
/-- The integer `n` is the residue `n_β(μ)` of the weight `μ` at the root `β`, for a positive
integer `p` and a structural homomorphism `π : U⁰ → F` to a field `F` over `k`, given as `s` in
one of two cases:

* Case 1, `s = .inl π`: `U⁰` is the symmetric algebra over `k` of `𝔥 = k ⊗ N`;
* Case 2, `s = .inr (ζ, π)`: `U⁰` is the group algebra over `k` of the root lattice and `ζ` is
  the root of unity of the quantum group.

The residue satisfies `0 < n ≤ p`, and

* in Case 1, `π(H_β) + ⟨μ + ρ, β^∨⟩ = n · 1` in `F`;
* in Case 2, `π(K_β)² ζ ^ (2 d_β ⟨μ + ρ, β^∨⟩) = ζ ^ (2 d_β n)` in `F`.

Here `ρ` is half the sum of the positive roots, so `⟨μ + ρ, β^∨⟩ = ⟨μ, β^∨⟩ + m` where `2 m` is
the sum of the `⟨α, β^∨⟩` over the positive roots `α`. The integers `d_α` attached to the roots
are the positive integers, least possible, for which `d_α ⟨β, α^∨⟩` is symmetric in `α` and `β`:
`d` is the least element of `P.symmetrizers`, with value `1` on the short roots of each component
and `2` or `3` on the long ones.

The source takes `p` prime and `k` algebraically closed of characteristic `p` in Case 1, and `ζ`
a primitive `p`-th root of unity with `k = ℚ(ζ)`, `p` odd and prime to the entries of the Cartan
matrix, in Case 2; its roots `β` are those of `R_π`, with `π(H_β)` in the prime field,
respectively `π(K_β) ^ (2 p) = 1`.

Convention: a relation where the source has a function: on the source's hypotheses exactly one `n` is the residue at a root `β` of `R_π`, else possibly none. `p`, `k`, `ζ` are arbitrary; no `n` is a residue if the sum of the `⟨α, β^∨⟩` over positive `α` is odd (never if `P` is reduced).

See more: andersen-jantzen-soergel p.62
See more: andersen-jantzen-soergel p.62 -/
def IsResidue {k F : Type*} [Field k] [Field F] [Algebra k F] (p : ℕ)
    (s : (SymmetricAlgebra k (k ⊗[ℤ] N) →ₐ[k] F) ⊕
      kˣ × (AddMonoidAlgebra k (P.rootSpan ℤ) →ₐ[k] F))
    (μ : M) (β : ι) (n : ℤ) : Prop :=
  0 < n ∧ n ≤ p ∧ ∃ m : ℤ, 2 * m = ∑ α ∈ Finset.univ.filter b.IsPos, P.pairing α β ∧
    match s with
    | .inl π => π (P.cartanElement k β) + ((P.coroot' β μ + m : ℤ) : F) = (n : F)
    | .inr (ζ, π) => ∃ d : ι → ℕ, IsLeast P.symmetrizers d ∧
      π (P.torusElement k β) ^ 2 * algebraMap k F ζ ^ (2 * (d β : ℤ) * (P.coroot' β μ + m)) =
        algebraMap k F ζ ^ (2 * (d β : ℤ) * n)

end Base

end RootPairing
