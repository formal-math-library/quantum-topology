import Canon.Skein.Cluster.Ensemble.Mutation
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid

noncomputable section

namespace ClusterAlgebra

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Feed

/-- The elementary feed cluster transformations: the mutation `μ_k : i → μ_k(i)` in a direction
`k` and the feed isomorphism (relabelling) `σ : i → σ · i` for a permutation `σ` of `I`.

See more: fock-goncharov-quantum-dilogarithm p.4
See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.12
Convention: the index set `I` is fixed and the multipliers are integers, as on p.12; bijections to other finite sets and rational multipliers, as on p.4, are in `Cluster.RationalFeed.ClusterTransformation`. -/
inductive ClusterStep : Feed I → Feed I → Type
  | mutate (i : Feed I) (k : I) : ClusterStep i (i.mutate k)
  | relabel (i : Feed I) (σ : Equiv.Perm I) : ClusterStep i (i.relabel σ)

/-- The label of an elementary feed cluster transformation: `inl k` for `μ_k`, `inr σ` for `σ`.
See more: fock-goncharov-quantum-dilogarithm, §1.1, unnumbered.
Catalogue: qt-def-feed-cluster-transformation. -/
def ClusterStep.label {i j : Feed I} : ClusterStep i j → I ⊕ Equiv.Perm I
  | .mutate _ k => .inl k
  | .relabel _ σ .. => .inr σ

end Feed

/-- Feeds with index set `I` as the vertices of the quiver of elementary feed cluster
transformations.

See more: fock-goncharov-quantum-dilogarithm p.4
See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.12
Convention: one finite index set `I` and integer multipliers, where p.4 has the feeds on all finite sets with rational ones; the index sets of two feeds that a transformation joins are in bijection. -/
def FeedQuiver (I : Type) [Fintype I] : Type := Feed I

/-- The arrows `i ⟶ j` of `FeedQuiver I` are the elementary feed cluster transformations.
See more: fock-goncharov-quantum-dilogarithm, §1.1, unnumbered.
Catalogue: qt-def-feed-cluster-transformation. -/
instance : Quiver (FeedQuiver I) := ⟨fun i j => Feed.ClusterStep (I := I) i j⟩

namespace Feed

/-- A feed cluster transformation `c : i → j`: a finite composite of mutations and feed
isomorphisms, i.e. a path from `i` to `j` in `FeedQuiver I`.
See more: fock-goncharov-quantum-dilogarithm, §1.1, unnumbered.
Catalogue: qt-def-feed-cluster-transformation. -/
abbrev ClusterTransformation (i j : Feed I) : Type := Quiver.Path (V := FeedQuiver I) i j

/-- The word of a feed cluster transformation: the labels of its steps in order of application.
See more: fock-goncharov-quantum-dilogarithm, §1.1, unnumbered.
Catalogue: qt-def-feed-cluster-transformation. -/
def ClusterTransformation.word {i : Feed I} :
    {j : Feed I} → i.ClusterTransformation j → List (I ⊕ Equiv.Perm I)
  | _, .nil => []
  | _, .cons c e => ClusterTransformation.word c ++ [ClusterStep.label (I := I) e]

end Feed

end ClusterAlgebra
