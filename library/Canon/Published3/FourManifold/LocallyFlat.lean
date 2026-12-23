import Canon.TopManifold.Submanifold

/-!
# Locally flat points of a subset of a manifold

## Main definitions

* `Published3.IsLocallyFlatAt n k C x`: the subset `C` of an `n`-manifold is locally flat of
  dimension `k` at the point `x`.
-/

namespace Published3

/-- The subset `C` of the `n`-dimensional manifold `M` is **locally flat** of dimension `k ≤ n` at
its point `x`: some homeomorphism from an open neighbourhood of `x` in `M` onto an open subset of
`ℝⁿ` takes the points of `C`, and no others, to the points of a coordinate `k`-plane. For a surface
in a 4-manifold `n = 4` and `k = 2`.

See more: fnop-foundations-four-manifolds p.12
See more: fnop-foundations-four-manifolds p.10
Convention: the chart is only continuous; the plane is spanned by the first `k` coordinates; `x` is an interior point of `C` and of `M`. -/
def IsLocallyFlatAt {M : Type*} [TopologicalSpace M] (n k : ℕ) (C : Set M) (x : M) : Prop :=
  k ≤ n ∧ x ∈ C ∧ TopManifold.HasFlatChartAt n k C x

end Published3
