/-
The cup product pairing of the cohomology of an oriented manifold with its cohomology with compact
supports.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.CompactSupportCohomology
import Canon.Lemmas.AlgebraicTopology.RelChainClass
import Canon.TopManifold.ROrientation

/-!
# The cup product pairing with compact supports

On an oriented manifold `M` of dimension `p + q`, compact or not, the cup product of a class of
`H^p(M; R)` and a class of `H_c^q(M; R)` has compact support, and so it has a value on the
fundamental class of `M`.  For a field `R` this pairing is the one of Poincaré duality.

## Main definition

* `Published3.CompactSupport.IsCupPairing μ β`: the bilinear map `β` is the pairing
  `(a, b) ↦ ⟨a ∪ b, [M]⟩` of `H^p(M; R)` with `H_c^q(M; R)`.
-/

open AlgebraicTopology TopManifold TopologicalSpace

universe u v

noncomputable section

namespace Published3.CompactSupport

variable {M : Type u} [TopologicalSpace M]

/-- The integral singular chain `z` of the manifold `M` of dimension `n` with the orientation `μ`
represents the **fundamental class of `M` along the subset `K`**: its boundary lies in the
complement of `K`, and at every point `x` of `K` its class in `H_n(M, M ∖ {x}; ℤ)` is the generator
`μ_x`. -/
def IsFundamentalChain {n : ℕ} (μ : ROrientation ℤ n M) (K : Set M) (z : singularChain M n) :
    Prop :=
  singularChainBoundary M n z ∈ singularChainsIn M Kᶜ (n - 1) ∧
    ∀ x ∈ K, relChainClass {x}ᶜ n z = (μ.toFun x).val

/-- The bilinear map `β` is the **cup product pairing** `(a, b) ↦ ⟨a ∪ b, [M]⟩` of `H^p(M; R)` with
`H_c^q(M; R)`, for a manifold `M` of dimension `p + q` with the orientation `μ`, which need not be
compact.

Let `φ` be a `p`-cocycle of `M` and `ψ` a `q`-cocycle of `M` with support in a compact subset `K`,
that is, one that vanishes on the simplices in the complement of `K`.  Then `φ ∪ ψ` has support in
`K` too, and `β` takes on the classes of `φ` and `ψ` the value of `φ ∪ ψ` on every chain that
represents the fundamental class of `M` along `K`.

Original citation: Hatcher, Algebraic Topology, 3.3.
See more: standard notion (Maxim, Math 752 Topology Lecture Notes, Sections 4.3-4.4)
Convention: coefficients in any commutative ring; a relation, which the pairing alone satisfies (it is given by its values on cocycles). -/
def IsCupPairing {R : Type v} [CommRing R] {p q : ℕ} (μ : ROrientation ℤ (p + q) M)
    (β : singularCohomologyB R M R p →ₗ[R] compactSupportCohomology R M R q →ₗ[R] R) : Prop :=
  ∀ (K : Compacts M) (z : singularChain M (p + q)), IsFundamentalChain μ K z →
    ∀ (φ : singularCocyclesB R M R p) (ψ : relativeCocycles R M R (K : Set M)ᶜ q),
      β (Submodule.Quotient.mk φ)
          (compactSupportCohomology.ι R R q K (Submodule.Quotient.mk ψ)) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) p q φ.1 ψ.1) z

end Published3.CompactSupport
