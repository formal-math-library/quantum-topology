/-
The combinatorial Euler structures that spiders represent (Turaev).
-/
import Canon.Published2.EulerStructure.Chain
import Canon.Published2.EulerStructure.SpiderBasic

/-!
# Euler structures of spiders

Let `X` be a finite CW complex whose Euler characteristic vanishes, and let a spider have one foot
in each cell of `X`, or in each cell of a fundamental family in a covering of `X`.  The alternating
sum of its legs, projected to `X`, is an Euler chain.  In this way a spider represents a
combinatorial Euler structure on `X`.

## Main definitions

* `Published2.EulerStructure.Spider.toEulerChain`: the Euler chain of a spider.
* `Published2.EulerStructure.Spider.eulerStructure`: the Euler structure represented by a spider.
-/

universe u

open Topology Topology.CWComplex AlgebraicTopology

namespace Published2.EulerStructure.Spider

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : CWComplex.Finite (Set.univ : Set X)] {E : Type*} [TopologicalSpace E]
  {C : (Σ n, RelCWComplex.cell (Set.univ : Set X) n) → Set E}

/-- The **Euler chain of a spider**.  Let `X` be a finite CW complex whose Euler characteristic
`∑ c, (-1) ^ dim c` vanishes, and let `s` be a spider in a space `E` with one leg for every cell
`c` of `X`, ending in a subset `C c` of `E` that the map `p : E → X` sends into the open cell `c`:
for instance the cell over `c` of a fundamental family in a covering `E` of `X`, or, for the
identity of `X`, the open cell itself.  The Euler chain is the projection to `X` of the singular
1-chain `∑ c, (-1) ^ dim c • leg c`: the legs to the cells of even dimension are oriented away from
the body and the legs to the cells of odd dimension towards it.

See more: turaev-surgery-formula-torsions-sw p.15 -/
noncomputable def toEulerChain (s : Spider C) (p : C(E, X))
    (hp : ∀ c, Set.MapsTo p (C c) (RelCWComplex.openCell c.1 c.2))
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0) :
    EulerChain X where
  chain := signedCellSum fun c => simplexChain
    (p.comp ((s.leg c).toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _))))
  point c := p (s.foot c)
  point_mem c := hp c (s.foot c).2
  d_chain := by
    have h0 (c) : s.leg c (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0)) = s.body :=
      (s.leg c).source
    have h1 (c) : s.leg c (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1)) = s.foot c :=
      (s.leg c).target
    rw [d_signedCellSum_simplexChain]
    simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, ContinuousMap.coe_coe, h0, h1,
      signedCellSum_const, hX, zero_smul, sub_zero]

/-- The **Euler structure represented by a spider**: the class of the Euler chain of the spider.

See more: turaev-surgery-formula-torsions-sw p.15 -/
noncomputable def eulerStructure (s : Spider C) (p : C(E, X))
    (hp : ∀ c, Set.MapsTo p (C c) (RelCWComplex.openCell c.1 c.2))
    (hX : signedCellSum (fun _ : Σ n, RelCWComplex.cell (Set.univ : Set X) n => (1 : ℤ)) = 0) :
    EulerStructure X :=
  ofChain (s.toEulerChain p hp hX)

end Published2.EulerStructure.Spider
