/-
Cellular chains of a free abelian covering over the ring of Laurent polynomials.
-/
import Canon.AlgebraicTopology.CellularBasis
import Canon.Lemmas.Links2.LaurentChains

/-!
# Cellular chains of a free abelian covering over the Laurent polynomials

Let `p : E → X` be a regular covering of a CW complex whose group of covering transformations `G` is
free abelian, for instance the maximal free abelian covering, where `G` is the first homology group
of `X` modulo torsion.  A basis of `G` identifies the group ring of `G` with a ring of Laurent
polynomials, and the cellular chain complex of `E` becomes a complex of free modules over this ring.

## Main definitions

* `Published2.AbelianCovering.laurentComplex hp b`: the cellular chain complex of `E` over the
  Laurent polynomials.
* `Published2.AbelianCovering.laurentBasis f hp b o n`: its basis of lifted cells.
-/

universe u v w

open Topology.CWComplex

namespace Published2.AbelianCovering

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [Topology.CWComplex (Set.univ : Set X)] {p : E → X} {G : Type w} [AddCommGroup G] [AddAction G E]
  {ι : Type v}

/-- The **cellular chain complex of a free abelian covering over the Laurent polynomials**.  Let
`p : E → X` be a regular covering of a CW complex whose group `G` of covering transformations is
free abelian with basis `b`.  For the maximal free abelian covering, `G` is `H₁(X)` modulo torsion.
The group ring of `G` is the ring `ℤ[t_i, t_i⁻¹]` of Laurent polynomials, and the cellular chain
complex `C_*(E)`, for the CW structure lifted from `X`, is a complex of modules over this ring: the
variable `t_i` acts by the covering transformation `b i`.

See more: kitayama-survey-thurston-norm p.12
Convention: for every regular covering with a free abelian group; in the source it is the maximal free abelian covering of a 3-manifold, and the group ring is identified with Laurent polynomials in the example. -/
noncomputable def laurentComplex (hp : IsAddQuotientCoveringMap p G) (b : Module.Basis ι ℤ G) :
    ChainComplex (ModuleCat.{u} (AddMonoidAlgebra ℤ (ι →₀ ℤ))) ℕ :=
  ((ModuleCat.restrictScalars (laurentEquiv b).toRingHom).mapHomologicalComplex
    (ComplexShape.down ℕ)).obj (coveringCellularChainComplex hp.toMultiplicative)

/-- The **basis of lifted cells** of the cellular chains over the Laurent polynomials, which makes
them a based chain complex: one cell of `E` above each cell of `X`, the fundamental family `f`, with
the orientations `o`.

See more: turaev-surgery-formula-torsions-sw p.15
Convention: the source takes the covering with the group `H₁(X)`; the basis is indexed by the cells of `X`, without an order, and the sign `1` is the orientation of the characteristic map. -/
noncomputable def laurentBasis (f : FundamentalFamily p) (hp : IsAddQuotientCoveringMap p G)
    (b : Module.Basis ι ℤ G) (o : ∀ n, cell (Set.univ : Set X) n → ℤˣ) (n : ℕ) :
    Module.Basis (cell (Set.univ : Set X) n) (AddMonoidAlgebra ℤ (ι →₀ ℤ))
      ((laurentComplex hp b).X n) :=
  restrictBasis (laurentEquiv b) (f.cellularBasis hp.toMultiplicative o n)

end Published2.AbelianCovering
