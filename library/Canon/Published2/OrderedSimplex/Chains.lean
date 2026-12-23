/-
The simplicial chain complex of an ordered simplicial complex.
-/
import Canon.Lemmas.SimplicialComplex.OrderedFace
import Canon.Published2.OrderedSimplex
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The simplicial chain complex of an ordered simplicial complex

In an ordered simplicial complex every simplex carries a total order of its vertices, compatible
with passing to faces.  This is what the alternating sum of the faces of a simplex needs.  An
example is the barycentric subdivision of a complex, where the vertices of a simplex, the
barycentres of faces, are ordered by inclusion.

## Main definitions

* `Published2.OrderedSimplex.chainComplex K R`: the simplicial chain complex of the ordered complex
  `K` with coefficients in the ring `R`.
-/

universe u v

namespace Published2.OrderedSimplex

variable {V : Type u} (K : OrderedSimplicialComplex V) (R : Type v) [Ring R]

/-- The boundary map `∂⟨v₀, …, vₙ₊₁⟩ = ∑ᵢ (-1)ⁱ ⟨v₀, …, v̂ᵢ, …, vₙ₊₁⟩`. -/
private noncomputable def boundaryMap (n : ℕ) :
    (K.OrderedSimplex (n + 1) →₀ R) →ₗ[R] (K.OrderedSimplex n →₀ R) :=
  Finsupp.linearCombination R fun σ =>
    ∑ i : Fin (n + 2), ((-1) ^ (i : ℕ) : ℤ) • Finsupp.single (face σ i) (1 : R)

private theorem boundaryMap_comp (n : ℕ) : boundaryMap K R n ∘ₗ boundaryMap K R (n + 1) = 0 := by
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, boundaryMap,
    Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul, Finset.smul_sum, smul_smul,
    ← pow_add]
  refine Fin.sum_sum_neg_one_pow_smul_eq_zero
    (fun j i => Finsupp.single (face (face σ j) i) (1 : R)) fun j i hji => ?_
  congr 1
  refine Subtype.ext (funext fun k => congrArg σ.1 (Fin.ext ?_))
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp_all <;> omega

/-- The **simplicial chain complex** of an ordered simplicial complex `K` with coefficients in a
ring `R`.  The `n`-chains are the free `R`-module on the `n`-simplices `⟨v₀, …, vₙ⟩`, with their
vertices in order, and `∂⟨v₀, …, vₙ⟩ = ∑ᵢ (-1)ⁱ ⟨v₀, …, v̂ᵢ, …, vₙ⟩`.

Each simplex has its own order of the vertices, and these orders need not come from an order of all
the vertices of `K`.  If they do, this is `AbstractSimplicialComplex.simplicialChainComplex`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.18.
See more: Friedl, Algebraic topology I-VI, §63.1, Definition and Lemma 63.2; Gathmann, Algebraic
Topology of Smooth Manifolds, Construction 4.23
See more: standard notion (Friedl, Algebraic topology I-VI, §63.1, Definition before Lemma 63.2; Gathmann,
Algebraic Topology of Smooth Manifolds, Construction 4.23; Sossinsky, Topology-2, for the
`Δ`-complex given by `K`)
Convention: each simplex has its own order of the vertices, compatible with passing to faces; a standard treatment takes these orders from a total order of all vertices. -/
noncomputable def chainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (K.OrderedSimplex n →₀ R))
    (fun n => ModuleCat.ofHom (boundaryMap K R n))
    (fun n => ModuleCat.hom_ext (boundaryMap_comp K R n))

end Published2.OrderedSimplex
