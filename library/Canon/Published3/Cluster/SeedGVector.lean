import Canon.Cluster.DonaldsonThomas

/-!
# g-vectors of the seeds reached by mutation

The g-vector of a cluster variable is a tropical point of the dual cluster variety: in the seed of
the variable its coordinates are those of a basis vector, and in the initial seed they are the
g-vector in the sense of Fomin and Zelevinsky. The g-vectors of a seed generate its cluster chamber.

## Main definition

* `Published3.Cluster.seedGVector b ks i`: the g-vector of the `i`-th cluster variable of the seed
  reached by the mutations `ks`.
-/

namespace Published3.Cluster

/-- The **g-vector of a cluster variable** with respect to the seed with the exchange matrix `b`:
for the `i`-th variable of the seed reached by the mutations `ks`, the first one first, it is the
tropical point with the coordinates of the basis vector `f i` in that seed, written in the
coordinates of the initial seed. The mutations are undone one by one, each by the piecewise linear
map between the tropical points in the coordinates of neighbouring seeds.

See more: ghkk-canonical-bases-cluster p.55
See more: ghkk-canonical-bases-cluster p.56
See more: ghkk-canonical-bases-cluster p.34
Convention: `b i k = {e k, e i} * d i` is the entry `ε k i` of the source; at a frozen index the column of `b` is not used, and any values may stand there. -/
def seedGVector {I : Type*} [DecidableEq I] (b : Matrix I I ℤ) (ks : List I) (i : I) : I → ℤ :=
  _root_.Cluster.tropicalXRun (ks.foldl (_root_.Cluster.matrixMutation id) b) ks.reverse
    (Pi.single i 1)

end Published3.Cluster
