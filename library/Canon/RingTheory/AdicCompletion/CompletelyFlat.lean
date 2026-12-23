import Canon.RingTheory.AdicCompletion.Derived
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.RingTheory.Etale.Basic

noncomputable section

open CategoryTheory

universe w u

namespace DerivedCategory

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- `H^i(M ⊗^L_A N) = 0`, stated dually: for every injective `A`-module `E`, every map
`M → Hom_A(N, E)[-i]` in `D(A)` is zero.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-def-i-completely-flat. -/
def IsZeroTensorCohomology (M : DerivedCategory (ModuleCat.{u} A)) (N : ModuleCat.{u} A)
    (i : ℤ) : Prop :=
  ∀ (E : ModuleCat.{u} A), Injective E → ∀ φ : M ⟶
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A (N →ₗ[A] E)))⟦-i⟧, φ = 0

/-- `M ∈ D(A)` is `I`-completely flat: for every `A`-module `N` each of whose elements is killed
by a power of `I`, `M ⊗^L_A N` is concentrated in cohomological degree `0`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-def-i-completely-flat. -/
def IsCompletelyFlat (I : Ideal A) (M : DerivedCategory (ModuleCat.{u} A)) : Prop :=
  ∀ N : ModuleCat.{u} A, (∀ x : N, ∃ k : ℕ, ∀ c ∈ I ^ k, c • x = 0) →
    ∀ i : ℤ, i ≠ 0 → IsZeroTensorCohomology M N i

/-- `M ∈ D(A)` is `I`-completely faithfully flat: it is `I`-completely flat and the flat
`A/I`-module `F = M ⊗^L_A A/I` is faithfully flat, i.e. `H^0(M ⊗^L_A N) = F ⊗_{A/I} N ≠ 0` for
every nonzero `A`-module `N` killed by `I`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-def-i-completely-faithfully-flat. -/
def IsCompletelyFaithfullyFlat (I : Ideal A) (M : DerivedCategory (ModuleCat.{u} A)) : Prop :=
  IsCompletelyFlat I M ∧ ∀ N : ModuleCat.{u} A, (∀ c ∈ I, ∀ x : N, c • x = 0) → Nontrivial N →
    ¬ IsZeroTensorCohomology M N 0

/-- `M ∈ D(A)` has `I`-complete Tor amplitude in `[a, b]` (cohomological indexing): for every
`I`-power-torsion `A`-module `N`, `M ⊗^L_A N ∈ D^{[a, b]}`, i.e. `H^i(M ⊗^L_A N) = 0` for
`i < a` and for `i > b`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-def-i-complete-tor-amplitude. -/
def HasCompleteTorAmplitudeIn (I : Ideal A) (a b : ℤ) (M : DerivedCategory (ModuleCat.{u} A)) :
    Prop :=
  ∀ N : ModuleCat.{u} A, (∀ x : N, ∃ k : ℕ, ∀ c ∈ I ^ k, c • x = 0) →
    ∀ i : ℤ, i < a ∨ b < i → IsZeroTensorCohomology M N i

/-- `M ∈ D(A)` has finite `I`-complete Tor amplitude: for some `c ≥ 0`, `M ⊗^L_A −` sends
`I`-power-torsion `A`-modules into `D^{[-c, c]}`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-def-i-complete-tor-amplitude. -/
def HasFiniteCompleteTorAmplitude (I : Ideal A) (M : DerivedCategory (ModuleCat.{u} A)) : Prop :=
  ∃ c : ℕ, HasCompleteTorAmplitudeIn I (-c) c M

end DerivedCategory

namespace Algebra

open DerivedCategory

/-- A commutative `A`-algebra `R` is `I`-completely étale: `R` is derived `I`-complete,
`R ⊗^L_A A/I` is concentrated in degree `0` (so it is `R/IR`), and `R/IR` is étale over `A/I`.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-def-i-completely-tale. -/
structure IsCompletelyEtale {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    (I : Ideal A) (R : Type u) [CommRing R] [Algebra A R] : Prop where
  isDerivedComplete : IsDerivedComplete I
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A R))
  tensor_quotient : ∀ i : ℤ, i ≠ 0 → IsZeroTensorCohomology
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A R)) (ModuleCat.of A (A ⧸ I)) i
  etale : Algebra.Etale (A ⧸ I) (R ⧸ I.map (algebraMap A R))

end Algebra
