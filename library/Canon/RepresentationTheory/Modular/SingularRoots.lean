import Canon.LinearAlgebra.RootSystem.AffineWeylGroup
import Mathlib.LinearAlgebra.RootSystem.Base


namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

def singularRoots {A : Type*} [CommRing A] (p : ℕ) (π : N →+ A) : Set ι :=
  {i | ¬ IsUnit (π (P.coroot i) ^ p - π (P.coroot i))}

def singularRootsQuantum {A : Type*} [CommRing A] (p : ℕ)
    (χ : Multiplicative (P.rootSpan ℤ) →* A) : Set ι :=
  {i | ¬ IsUnit (χ (Multiplicative.ofAdd (P.rootSpanMem ℤ i)) ^ (2 * p) - 1)}

def affineWeylGroupLevelOn {R M' N' : Type*} [CommRing R] [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] (Q : RootPairing ι R M' N') (S : Set ι) (p : ℤ) :
    Subgroup (M' ≃ᵃ[R] M') :=
  Subgroup.closure {w | ∃ i ∈ S, ∃ m : ℤ, w = Q.affineReflection i (m * p)}

namespace Base

variable {P} [Fintype ι] (b : P.Base)

open scoped Classical in
/-- The integer `⟨ρ, β^∨⟩` for the root `β` of index `i`, where `ρ` is half the sum of the
positive roots for the base `b`, `β^∨` is the coroot of `β` and `⟨ , ⟩` is the pairing of
weights with coroots: half the sum of the integers `⟨α, β^∨⟩` over the positive roots `α`. It
is the shift by `ρ` in `⟨μ + ρ, β^∨⟩ = ⟨μ, β^∨⟩ + ⟨ρ, β^∨⟩`, which enters the residue
`n_β(μ)` of a weight `μ` at `β`.

Convention: `ρ` need not be a weight and is not formed, only its pairing with a coroot. For a reduced root pairing, as in the source, the sum over the positive roots is even and the value is the height of the coroot `β^∨` over the simple coroots; otherwise the half is rounded down to an integer. -/
noncomputable def rhoPairing (i : ι) : ℤ :=
  (∑ j ∈ Finset.univ.filter b.IsPos, P.pairing j i) / 2

end Base

end RootPairing
