/-
The seed obtained by a sequence of seed mutations.
-/
import Canon.Cluster.FieldSeedMutationAt

/-!
# Sequences of seed mutations

The seeds of a cluster algebra of geometric type are those obtained from one seed by sequences of
seed mutations.

## Main definition

* `Published2.SeedRun.mutateAlong`: the labelled seed obtained by a sequence of mutations.
-/

namespace Published2.SeedRun

/-- The labelled seed `μ_{k_N} ⋯ μ_{k₁} (x, B)` that is obtained from `S = (x, B)` by the sequence
of seed mutations in the directions `ks = [k₁, …, k_N]`, the one at `k₁` first.  Each mutation
changes the family and the matrix of the seed that it is applied to.

See more: berenstein-zelevinsky-quantum-cluster p.4
See more: berenstein-zelevinsky-quantum-cluster p.5
See more: nakajima-quiver-varieties-cluster p.13
See more: hernandez-leclerc-cluster-algebras-quantum p.27
Convention: the labels are kept; like one mutation (`Cluster.SkewSymmetrizableSeed.mutationAt`) it is a map on all pairs of a family in a field and an integer matrix, seeds or not. -/
def mutateAlong {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)} (ks : List ex)
    (S : (Fin m → F) × Matrix (Fin m) ex ℤ) : (Fin m → F) × Matrix (Fin m) ex ℤ :=
  ks.foldl (fun T k => Cluster.SkewSymmetrizableSeed.mutationAt k T.1 T.2) S

end Published2.SeedRun
