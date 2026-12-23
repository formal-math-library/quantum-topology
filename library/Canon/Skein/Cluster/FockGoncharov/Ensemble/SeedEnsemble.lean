import Canon.Skein.Cluster.FockGoncharov.Ensemble.OfSeed

/-!
# The cluster ensemble of a seed

A seed `s` gives two positive spaces `A_{|s|}` and `X_{|s|}` with the same coordinate groupoid
`G_{|s|}`, whose objects are the seeds of the class of `s`.  When the exchange numbers of `s` are
integers, the projections `p_t : A_t → X_t` of the seed tori, `p_t^* X_a = ∏_b A_b^(ε_ab)`,
commute with the cluster transformations and so make one monomial morphism of positive spaces
`p : A_{|s|} → X_{|s|}`.  The two spaces with this morphism are the cluster ensemble of `s`.

## Main definitions

* `ClusterEnsemble.LatticeSeed.ensemble`: the cluster ensemble attached to a seed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- The **cluster ensemble** attached to a seed `s` whose exchange numbers `ε_ab` are integers:
the positive spaces `A_{|s|}` and `X_{|s|}`, which have the same coordinate groupoid `G_{|s|}`,
together with the monomial morphism of positive spaces `p : A_{|s|} → X_{|s|}` that is the
identity on the coordinate groupoid and whose chart at a seed `t` of the class of `s` is the
projection `p_t : A_t → X_t` with `p_t^* X_a = ∏_b A_b^(ε_ab)`, for the exchange matrix `ε`
of `t`.

See more: fock-goncharov-cluster-ensembles p.10
See more: fock-goncharov-cluster-ensembles p.9
Convention: the seed comes with its lattice (`LatticeSeed`). The hypothesis `IntegralAll s` asks every `ε_ab` to be an integer, for two frozen indices `a`, `b` too, where a seed allows other rational numbers: the monomials `∏_b A_b^(ε_ab)` have no meaning without it, and it passes to every seed of the class. -/
def ensemble (s : LatticeSeed I Λ) (h : IntegralAll s) :
    Σ (A : PositiveSpace.{0}) (X : PositiveSpace.{0}), A.Hom X :=
  ⟨aPositiveSpace s, xPositiveSpace s, ensembleMap s h⟩

end ClusterEnsemble.LatticeSeed
