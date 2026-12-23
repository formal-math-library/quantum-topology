import Canon.RingTheory.HopfAlgebra.QuantumSLTwo.FrobeniusInjective.Embedding

universe u

namespace QuantumSLTwoBasis

open QuantumSLTwo

variable (k : Type u) [CommRing k]

/-- The normal monomials form a `k`-basis of `O_q[SL₂]`, for every unit `q`.
See more: korinman-stated-skein-survey, proof of Theorem 2.22 (a PBW basis, named, not printed). -/
theorem basisStatement : BasisStatement k :=
  fun q => ⟨linearIndependent q, spanStatement⟩

/-- The proposition proved, unfolded. -/
example : BasisStatement k ↔
    ∀ q : kˣ, LinearIndependentStatement k q ∧ SpanStatement k q := Iff.rfl

/-- The whole construction: the basis, the Frobenius morphism on it, its injectivity for `0 < N`, and
the centrality of its image in the source's regime.
See more: karuo-korinman-semi-weight, Definition 8.3(3). -/
theorem build : Build k where
  basis := basisStatement k
  frobIndex_injective := frobIndex_injective
  frob_monomial := frobeniusMonomial
  frob_injective := frobeniusInjective
  frob_central := fun _ N => frobeniusCentral N

end QuantumSLTwoBasis
