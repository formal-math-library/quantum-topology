import Canon.RepresentationTheory.GroupAlgebra.Wedderburn
import Canon.RepresentationTheory.Modular.Block
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Intertwining

universe u v w x

namespace Representation

variable {R : Type u} [CommRing R] {G : Type v} [Group G] {M : Type w} [AddCommGroup M]
  [Module R M]

/-- The representation `ρ` is (isomorphic to) a *direct summand* of `σ`, written `ρ ∣ σ`: there
are intertwining maps `i : ρ → σ` and `r : σ → ρ` with `r ∘ i = id`, so that `σ ≅ ρ ⊕ ker r`.
See more: webb-finite-group-rep-theory, §11.6, unnumbered (prose, p. 210).
See more: webb-finite-group-rep-theory, Exercise 7 of Ch. 11, bracketed remark, p. 222.
Catalogue: rt-def-source-indecomposable-module, rt-def-trivial-source-module. -/
def IsDirectSummand {N : Type x} [AddCommGroup N] [Module R N] (ρ : Representation R G M)
    (σ : Representation R G N) : Prop :=
  ∃ (i : IntertwiningMap ρ σ) (r : IntertwiningMap σ ρ), r.comp i = IntertwiningMap.id ρ

/-- For a vertex `Q` of `ρ`, an indecomposable representation `σ` of `Q` is a *source* of `ρ` if
`ρ` is a direct summand of the induced representation `σ ↑_Q^G`. Indecomposability of `ρ` is
not part of the definition (as for `IsVertex`); that of `σ` is.
See more: webb-finite-group-rep-theory, §11.6, unnumbered (prose, p. 210).
Catalogue: rt-def-source-indecomposable-module. -/
def IsSource (ρ : Representation R G M) (Q : Subgroup G) {T : Type x} [AddCommGroup T]
    [Module R T] (σ : Representation R Q T) : Prop :=
  ρ.IsVertex Q ∧ σ.IsIndecomposable ∧ ρ.IsDirectSummand (ind Q.subtype σ)

/-- A *trivial source module* (over a field of characteristic `p`: a *`p`-permutation module*)
is an indecomposable direct summand of a permutation module `RΩ`, `Ω` a finite `G`-set.
See more: webb-finite-group-rep-theory, Exercise 7 of Ch. 11, bracketed remark, p. 222.
Catalogue: rt-def-trivial-source-module. -/
def IsTrivialSource (ρ : Representation R G M) : Prop :=
  ρ.IsIndecomposable ∧
    ∃ (Ω : Type v) (_ : MulAction G Ω) (_ : Finite Ω), ρ.IsDirectSummand (ofMulAction R G Ω)

/-- `ρ` is an *endopermutation module* if `End_R(M)` has an `R`-basis whose set of vectors is
stable under conjugation `f ↦ ρ(g) ∘ f ∘ ρ(g)⁻¹` by every `g ∈ G`. No finite generation of `M`
is required (`Module.Finite R M` is not assumed); e.g. any vector space with the trivial action
satisfies the definition, whatever its dimension.
See more: broue-1990-isometries-parfaites, 6.3, parenthetical remark (unnumbered).
Catalogue: rt-def-endopermutation-module. -/
def IsEndopermutation (ρ : Representation R G M) : Prop :=
  ∃ (ι : Type w) (b : Module.Basis ι R (Module.End R M)),
    ∀ (g : G) (i : ι), ρ g * b i * ρ g⁻¹ ∈ Set.range b

end Representation
