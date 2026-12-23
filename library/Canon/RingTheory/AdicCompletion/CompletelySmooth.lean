import Canon.RingTheory.AdicCompletion.CompletelyFlat
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.RingHom.Smooth

noncomputable section

open CategoryTheory

universe w u

namespace Algebra

/-- A commutative `k`-algebra `S` is ind-smooth: the structure map `k → S` is, in
`CommRingCat`, a filtered colimit of smooth ring maps `k → D_j` (the diagram indexed by a small
filtered category in the universe of `k` and `S`). Equivalently, `S` is a filtered colimit of
smooth `k`-algebras.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-def-i-completely-ind-smooth. -/
def IndSmooth (k S : Type u) [CommRing k] [CommRing S] [Algebra k S] : Prop :=
  (RingHom.toMorphismProperty RingHom.Smooth).ind.{u} (CommRingCat.ofHom (algebraMap k S))

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

open DerivedCategory

/-- A commutative `A`-algebra `R` is `I`-completely smooth: `R` is derived `I`-complete,
`R ⊗^L_A A/I` is concentrated in cohomological degree `0` (so it is `R/IR`), and `R/IR` is a
smooth `A/I`-algebra.
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-def-i-completely-smooth. -/
structure IsCompletelySmooth (I : Ideal A) (R : Type u) [CommRing R] [Algebra A R] : Prop where
  /-- `R` is derived `I`-complete. -/
  isDerivedComplete : IsDerivedComplete I
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A R))
  /-- `H^i(R ⊗^L_A A/I) = 0` for `i ≠ 0`. -/
  tensor_quotient : ∀ i : ℤ, i ≠ 0 → IsZeroTensorCohomology
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A R)) (ModuleCat.of A (A ⧸ I)) i
  /-- `R/IR` is smooth over `A/I`. -/
  smooth : Algebra.Smooth (A ⧸ I) (R ⧸ I.map (algebraMap A R))

/-- A commutative `A`-algebra `R` is `I`-completely ind-smooth: `R` is derived `I`-complete,
`R ⊗^L_A A/I` is concentrated in cohomological degree `0` (so it is `R/IR`), and `R/IR` is an
ind-smooth `A/I`-algebra (a filtered colimit of smooth `A/I`-algebras).
See more: Bhatt–Scholze, Prisms and prismatic cohomology, §1, unnumbered (before §2).
Catalogue: nt-def-i-completely-ind-smooth. -/
structure IsCompletelyIndSmooth (I : Ideal A) (R : Type u) [CommRing R] [Algebra A R] :
    Prop where
  /-- `R` is derived `I`-complete. -/
  isDerivedComplete : IsDerivedComplete I
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A R))
  /-- `H^i(R ⊗^L_A A/I) = 0` for `i ≠ 0`. -/
  tensor_quotient : ∀ i : ℤ, i ≠ 0 → IsZeroTensorCohomology
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A R)) (ModuleCat.of A (A ⧸ I)) i
  /-- `R/IR` is ind-smooth over `A/I`. -/
  indSmooth : Algebra.IndSmooth (A ⧸ I) (R ⧸ I.map (algebraMap A R))

end Algebra
