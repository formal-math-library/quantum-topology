import Canon.Lemmas.Links2.RelativeMayerVietoris

/-!
# The relative Mayer–Vietoris sequence of local homology

For a space `M` and closed subsets `K₁`, `K₂` of `M` there is an exact sequence

`⋯ → Hₙ(M, M − K₁ ∪ K₂) → Hₙ(M, M − K₁) × Hₙ(M, M − K₂) → Hₙ(M, M − K₁ ∩ K₂) → Hₙ₋₁(M, M − K₁ ∪ K₂)
→ ⋯`

of singular homology modules with coefficients in a commutative ring `R`.

## Main definitions

* `Published2.LocalHomology.restrictChains`: the restriction of relative chains from `(M, M − L)`
  to `(M, M − K)`, for `K ⊆ L`.
* `Published2.LocalHomology.restrictBoth`: the first map of the sequence.
* `Published2.LocalHomology.restrictDiff`: the second map of the sequence.
* `Published2.LocalHomology.connecting`: the connecting homomorphism.
* `Published2.LocalHomology.mayerVietorisSequence`: the sequence.
-/

universe u

open CategoryTheory TopCat

namespace Published2.LocalHomology

variable (R : Type u) [CommRing R] (M : TopCat.{u})

/-- The restriction of relative singular chains from `(M, M − L)` to `(M, M − K)`, for subsets
`K ⊆ L` of a space `M`: the chain map that the inclusion of pairs induces. It sends the class of a
chain of `M` modulo the chains of `M − L` to its class modulo the chains of `M − K`.

See more: standard textbooks
Convention: singular chains are normalised, with degenerate simplices zero, and their degrees run over `ℤ`. -/
noncomputable def restrictChains {K L : Set M} (h : K ⊆ L) :
    relativeSingularChains R (pair M Lᶜ) ⟶ relativeSingularChains R (pair M Kᶜ) :=
  relativeChainsRestrict R M (Set.compl_subset_compl.2 h)

/-- The first map `a ↦ (a, a)` of the relative Mayer–Vietoris sequence: it restricts a class of
`Hₙ(M, M − K₁ ∪ K₂)` to `K₁` and to `K₂`.

See more: standard textbooks -/
noncomputable def restrictBoth (K₁ K₂ : Set M) (n : ℤ) :
    (relativeSingularHomologyFunctor R n).obj (pair M (K₁ ∪ K₂)ᶜ) →ₗ[R]
      (relativeSingularHomologyFunctor R n).obj (pair M K₁ᶜ) ×
        (relativeSingularHomologyFunctor R n).obj (pair M K₂ᶜ) :=
  (localHomologyRestrict R M Set.subset_union_left n).hom.prod
    (localHomologyRestrict R M Set.subset_union_right n).hom

/-- The second map `(a, b) ↦ a - b` of the relative Mayer–Vietoris sequence: the difference of the
restrictions to `K₁ ∩ K₂` of a class of `Hₙ(M, M − K₁)` and a class of `Hₙ(M, M − K₂)`.

See more: standard textbooks -/
noncomputable def restrictDiff (K₁ K₂ : Set M) (n : ℤ) :
    (relativeSingularHomologyFunctor R n).obj (pair M K₁ᶜ) ×
        (relativeSingularHomologyFunctor R n).obj (pair M K₂ᶜ) →ₗ[R]
      (relativeSingularHomologyFunctor R n).obj (pair M (K₁ ∩ K₂)ᶜ) :=
  (localHomologyRestrict R M Set.inter_subset_left n).hom.coprod
    (-(localHomologyRestrict R M Set.inter_subset_right n).hom)

variable {M} in
/-- The connecting homomorphism `Hₙ₊₁(M, M − K₁ ∩ K₂) → Hₙ(M, M − K₁ ∪ K₂)` of the relative
Mayer–Vietoris sequence, for closed subsets `K₁` and `K₂` of `M`. It is the connecting homomorphism
of the short exact sequence

`0 → C(M, M − K₁ ∪ K₂) → C(M, M − K₁) × C(M, M − K₂) → C(M) / (C(M − K₁) + C(M − K₂)) → 0`

with the maps `a ↦ (a, a)` and `(a, b) ↦ a - b`, whose last term has the homology of
`(M, M − K₁ ∩ K₂)`. A chain with boundary `a₁ + a₂`, where `aᵢ` is a chain of `M − Kᵢ`, goes to the
class of `a₂`.

See more: standard textbooks
Convention: `M` is any space and `K₁`, `K₂` are closed, where the source takes compact subsets of a manifold. -/
noncomputable def connecting {K₁ K₂ : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂) (n : ℤ) :
    (relativeSingularHomologyFunctor R (n + 1)).obj (pair M (K₁ ∩ K₂)ᶜ) →ₗ[R]
      (relativeSingularHomologyFunctor R n).obj (pair M (K₁ ∪ K₂)ᶜ) :=
  have := RelativeMayerVietoris.quasiIso_mayerVietorisComparison R M h₁ h₂
  (inv (HomologicalComplex.homologyMap (mayerVietorisComparison R M K₁ K₂) (n + 1)) ≫
    mayerVietorisδ R M K₁ K₂ (RelativeMayerVietoris.mayerVietorisShortComplex_shortExact R M K₁ K₂)
      (n + 1) n rfl).hom

variable {M} in
/-- The **relative Mayer–Vietoris sequence** of two closed subsets `K₁` and `K₂` of a space `M`, in
its part from degree `n + 1` to degree `n`:

`Hₙ₊₁(M, M − K₁ ∪ K₂) → Hₙ₊₁(M, M − K₁) × Hₙ₊₁(M, M − K₂) → Hₙ₊₁(M, M − K₁ ∩ K₂)
→ Hₙ(M, M − K₁ ∪ K₂) → Hₙ(M, M − K₁) × Hₙ(M, M − K₂)`.

Its maps are `a ↦ (a, a)`, `(a, b) ↦ a - b`, the connecting homomorphism, and again `a ↦ (a, a)`.
The parts for all `n` overlap, each in the last two terms with the next lower one, and together they
are the whole sequence.

See more: standard textbooks
Convention: `M` is any space and `K₁`, `K₂` are closed, where the source takes compact subsets of a manifold. -/
noncomputable def mayerVietorisSequence {K₁ K₂ : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂)
    (n : ℤ) : ComposableArrows (ModuleCat.{u} R) 4 :=
  .mk₄ (ModuleCat.ofHom (restrictBoth R M K₁ K₂ (n + 1)))
    (ModuleCat.ofHom (restrictDiff R M K₁ K₂ (n + 1))) (ModuleCat.ofHom (connecting R h₁ h₂ n))
    (ModuleCat.ofHom (restrictBoth R M K₁ K₂ n))

end Published2.LocalHomology
