import Canon.RepresentationTheory.Modular.Alcove
import Canon.RepresentationTheory.Modular.SingularRoots.Subsystem
import Canon.RepresentationTheory.Modular.PAlcove
import Mathlib.CategoryTheory.Functor.Basic

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

def rankOneRoots (P : RootPairing ι ℤ M N) (β : ι) : Set ι :=
  {β, P.reflectionPerm β β}

namespace Base

variable [Fintype ι] {P : RootPairing ι ℤ M N} (b : P.Base)

def dotAffineWeylGroupOn (p : ℕ) (S : Set ι) : Subgroup (M ≃ᵃ[ℤ] M) :=
  Subgroup.closure {w | ∃ α ∈ S, ∃ m : ℤ, w = P.affineReflection α (m * p - b.rhoPairing α)}

def dotFacet (p : ℕ) (S : Set ι) (μ : M) : Set M :=
  {ν | ∀ α, (α ∈ S ∨ P.reflectionPerm α α ∈ S) → b.IsPos α → ∀ n : ℤ,
    (b.shiftedPairing ν α < n * p ↔ b.shiftedPairing μ α < n * p) ∧
    (n * p < b.shiftedPairing ν α ↔ n * p < b.shiftedPairing μ α)}

def dotFacetClosure (p : ℕ) (S : Set ι) (μ : M) : Set M :=
  {ν | ∀ α, (α ∈ S ∨ P.reflectionPerm α α ∈ S) → b.IsPos α → ∀ n : ℤ,
    (b.shiftedPairing μ α ≤ n * p → b.shiftedPairing ν α ≤ n * p) ∧
    (n * p ≤ b.shiftedPairing μ α → n * p ≤ b.shiftedPairing ν α)}

def DotOrbitsEquivalent (p : ℕ) (S : Set ι) (Ω Γ : Set M) : Prop :=
  ∃ μ ∈ Ω, ∃ ν ∈ Γ, ν ∈ b.dotFacet p S μ

def DotOrbitsEquivalentOfClosed (p : ℕ) (S : Set ι)
    (_hS : ∀ α ∈ S, ∀ β ∈ S, P.reflectionPerm α β ∈ S) (Ω Γ : Set M) : Prop :=
  ∃ μ ∈ Ω, ∃ ν ∈ Γ, ν ∈ b.dotFacet p S μ

def semiregularWeights (p : ℕ) (ν₀ : M) (β : ι) (m : ℤ) : Set M :=
  {μ | μ ∈ b.dotFacetClosure p Set.univ ν₀ ∧ ∀ w ∈ b.dotAffineWeylGroup p,
    w μ = μ ↔ w = 1 ∨ w = P.affineReflection β (m * p - b.rhoPairing β)}

/-- The semiregular orbits `Γ(s)_k = W_{p(k)}·μ(s)_k`, one for each `k`. Here `μ(s)_k` is a weight in
the closure of the facet of `ν₀ k` whose stabilizer in `W_{p(k)}` is `{1, s}`, `s` the affine
reflection in the hyperplane `⟨· + ρ, β^∨⟩ = m p(k)`. The orbits for different `k` belong to
different groups `W_{p(k)}` and are kept apart.
See more: Andersen–Jantzen–Soergel, §16.3, p. 214. -/
def semiregularOrbit {K : Type*} (p : K → ℕ) (ν₀ : K → M) (β : ι) (m : ℤ)
    (μ : ∀ k, b.semiregularWeights (p k) (ν₀ k) β m) (k : K) : Set M :=
  b.dotOrbit (p k) (μ k)

def separatingDotHyperplanes (p : ℕ) (v μ : M) : Set b.DotHyperplane :=
  {H | H.Below p μ ∧ H.level * p < p * P.coroot' H.root v ∨
    H.Above p μ ∧ p * P.coroot' H.root v < H.level * p}

def separatingDotHyperplanesInBox (p : ℕ) (v μ : M)
    (_hbox : ∀ α ∈ b.support, p * (P.coroot' α v - 1) ≤ P.coroot' α μ ∧
      P.coroot' α μ < p * P.coroot' α v) : Set b.DotHyperplane :=
  b.separatingDotHyperplanes p v μ

end Base

end RootPairing

namespace CategoryTheory

def wallCrossingComposite {C : Type*} [Category C] {S : Type*} (θ : S → C ⥤ C) (I : List S) :
    C ⥤ C :=
  I.foldr (fun s F => F ⋙ θ s) (𝟭 C)

end CategoryTheory
