import Canon.Cluster.SemifieldSeed

/-!
# Y-seeds and opposite seeds

The part of a labelled seed `(x, y, B)` that does not involve the cluster: the coefficients `y`, in
a semifield `P`, and the exchange matrix `B`. It mutates by itself. Inverting the coefficients and
changing the sign of the matrix gives the opposite seed, which has the same exchange relations.

## Main definitions

* `Published.Cluster.YSeed`: labelled Y-seeds.
* `Published.Cluster.YSeed.mutate`: Y-seed mutation.
* `Published.Cluster.oppositeSeed`: the opposite of a labelled seed.
-/

namespace Published.Cluster

open ClusterAlgebra _root_.Cluster

/-- A **labelled Y-seed** `(y, B)` in the semifield `P`, its entries labelled by `ι`: a family `y`
in `P`, the **coefficient tuple**, and a skew-symmetrizable integer matrix `B`, the **exchange
matrix**. Together with a cluster `x` it makes a labelled seed `(x, y, B)`.

See more: Fomin–Zelevinsky, Cluster algebras IV: Coefficients, Section 2
Convention: labels from any type. -/
@[ext]
structure YSeed (P : Type*) [CoefficientSemifield P] (ι : Type*) where
  /-- The coefficient tuple. -/
  y : ι → P
  /-- The exchange matrix. -/
  B : Matrix ι ι ℤ
  /-- The exchange matrix is skew-symmetrizable. -/
  skewSymmetrizable : B.IsSkewSymmetrizable

variable {P : Type*} [CoefficientSemifield P] {ι : Type*}

/-- **Y-seed mutation** in direction `k`: `(y, B) ↦ (y', B')`, where `B'` is the matrix mutation of
`B` at `k`, `y'_k = y_k⁻¹`, and `y'_j = y_j y_k ^ [b_kj]₊ (y_k ⊕ 1) ^ (-b_kj)` for `j ≠ k`.

See more: Fomin–Zelevinsky, Cluster algebras IV: Coefficients, Section 2 -/
def YSeed.mutate [DecidableEq ι] (Y : YSeed P ι) (k : ι) : YSeed P ι where
  y j := if j = k then (Y.y k)⁻¹
    else Y.y j * Y.y k ^ max (Y.B k j) 0 * (Y.y k + 1) ^ (-Y.B k j)
  B := matrixMutation id Y.B k
  skewSymmetrizable := isSkewSymmetrizable_matrixMutation Y.skewSymmetrizable k

/-- The **opposite** `(x, y⁻¹, -B)` of the labelled seed `(x, y, B)`: the cluster stays, and in the
exchange relation of every cluster variable the two monomials, with their coefficients, trade
places.

See more: fomin-zelevinsky-cluster-algebras-ii p.5
Convention: seeds are those of `Cluster.SemifieldSeed`, labelled and with `B` skew-symmetrizable; their coefficients are given by the ratios `y = p⁺ / p⁻`, so exchanging `p⁺` and `p⁻` inverts `y`. -/
def oppositeSeed {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F] (S : SemifieldSeed P F ι) :
    SemifieldSeed P F ι where
  x := S.x
  y j := (S.y j)⁻¹
  B := -S.B
  algebraicIndependent := S.algebraicIndependent
  generates := S.generates
  skewSymmetrizable := by
    obtain ⟨d, hd, hB⟩ := S.skewSymmetrizable
    exact ⟨d, hd, fun i j => by simp [hB i j]⟩

end Published.Cluster
