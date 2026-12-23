import Canon.Algebra.PDG.Module
import Canon.Lemmas.Links2.NilHecke.Differential

/-!
# The nilHecke algebra as a p-DG algebra

## Main definitions

* `Published2.NilHecke.pdgAlgebra k n a`: the nilHecke algebra on `n` strands with the differential
  `∂_a`.
-/

noncomputable section

open NilHecke

namespace Published2.NilHecke

universe u

/-- The p-DG algebra `(NH_n, ∂_a)`: the nilHecke algebra on `n` strands, graded by `deg x_i = 2` and
`deg δ_j = -2`, with the differential `∂_a` for a residue `a` modulo `p`.

See more: khovanov-qi-approach-categorification-some p.4
Convention: any ring of coefficients of characteristic `p`, the source's being a field. -/
def pdgAlgebra (k : Type u) [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] (n : ℕ) (a : ZMod p) :
    PDG.Alg k p 2 where
  carrier := StrandAlgebra k n
  grading := strandGrading k n
  d := differential (a.cast : k)
  isPDGAlgebra := ⟨gradedMonoid_strandGrading k n, isInternal_strandGrading k n,
    isLeibniz_differential _, fun _ _ => differential_mem_strandGrading _, differential_cast_pow _⟩

end Published2.NilHecke
