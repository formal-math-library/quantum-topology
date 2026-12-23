/-
The piecewise linear transformation of a sequence of mutations.
-/
import Canon.Published2.Cluster.TropicalMutation
import Canon.Published2.QuantumCluster.Lattice

/-!
# Tropical mutations along a sequence

A theta function has a label in every seed of a cluster algebra, a vector of a lattice which does not
depend on the seed. A mutation changes the labels by a piecewise linear transformation. The
transformation of a sequence of mutations is the composite, in which every mutation is made with the
vectors of the seed to which it is applied.

## Main definition

* `Published2.TropicalMutation.along`: the transformation of a sequence of mutations.
-/

namespace Published2.TropicalMutation

open QuantumCluster

variable {I M : Type*} [DecidableEq I] [AddCommGroup M]

/-- The piecewise linear transformation `T_{k_p} ∘ ⋯ ∘ T_{k₁}` of the lattice `M°` for a sequence
`[k₁, …, k_p]` of mutations that starts at a seed `e`. The seed is given by the vectors `v i = {e i, ·}`
of the lattice and by the linear forms `u i = d i • e i` on it, so that the exchange matrix has the entries
`ε i j = u j (v i)`. The transformation `T_k` of a seed adds `u k x` times the vector `v k` to `x` if
`u k x` is positive, and then the seed is mutated: `e k` becomes `-e k`, and `e i` becomes
`e i + [ε i k]₊ e k` for `i ≠ k`.

The theta function with the label `m` for the first seed has the label `T m` for the last one.

See more: ghkk-canonical-bases-cluster p.34
See more: ghkk-canonical-bases-cluster p.29
See more: ghkk-canonical-bases-cluster p.41
Convention: the maps are those of the lattice `M°`, on which Definition 1.22 defines `T_k`; the maps of the real vector space extend them; only the exchangeable indices are needed, so `I` may be the set of these. -/
def along : List I → (I → M) → (I → M →+ ℤ) → M → M
  | [], _, _, x => x
  | k :: ks, v, u, x =>
    along ks (mutatedBasis (Matrix.of fun i j => u j (v i)) k v)
      (mutatedBasis (Matrix.of fun i j => -u i (v j)) k u) (basic (v k) (u k) x)

end Published2.TropicalMutation
