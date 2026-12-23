import Canon.Published2.Submanifold.BoundarySliceChart

/-!
# Regular domains

A regular domain of a smooth manifold `M` without boundary is a closed subset that is a manifold
with boundary of the same dimension.  Near each of its points a chart of `M` straightens it to a
half-space, and these charts, restricted to the domain, make it a manifold with boundary.

## Main definitions

* `Published2.IsRegularDomain n D`: the subset `D` of a manifold of dimension `n` is a regular
  domain.
* `Published2.IsRegularDomain.halfSpaceChart`: the chart of `D` that comes from a chart of `M`.
* `Published2.IsRegularDomain.chartedSpace`: the atlas of the manifold with boundary `D`.
-/

open scoped ContDiff Manifold

namespace Published2

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

variable (n) in
/-- The subset `D` of the smooth manifold `M` of dimension `n` is a *regular domain*: it is closed,
and around each of its points there is a smooth chart of `M` in which `D` is the half-space where
the first coordinate is not negative.  At a boundary point of `D` this coordinate vanishes; around
an interior point a chart with positive first coordinate will do.

Original citation: Lee, Introduction to Smooth Manifolds.
See more: standard notion (Robbin and Salamon, Introduction to Differential Topology, regular domains)
Convention: `M` has no boundary and its dimension is at least one; the domain may have any number of components, and it may be empty or all of `M`. -/
def IsRegularDomain (D : Set M) : Prop :=
  IsClosed D ∧ ∀ x ∈ D, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
    x ∈ e.source ∧ Submanifold.IsBoundarySliceChart e D 0 ∅

namespace IsRegularDomain

variable {D : Set M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

private theorem model_apply_symm (h : Submanifold.IsBoundarySliceChart e D 0 ∅) {x : M}
    (hx : x ∈ e.source) (hD : x ∈ D) : (𝓡∂ n) ((𝓡∂ n).symm (e x)) = e x :=
  (𝓡∂ n).right_inv (by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact ((h.mem_iff x hx).1 hD).1)

private theorem symm_mem (h : Submanifold.IsBoundarySliceChart e D 0 ∅) {y : EuclideanHalfSpace n}
    (hy : (𝓡∂ n) y ∈ e.target) : e.symm ((𝓡∂ n) y) ∈ D :=
  (h.mem_iff _ (e.map_target hy)).2 ⟨by rw [e.right_inv hy]; exact y.2, by simp⟩

open Classical in
/-- A chart `e` of the manifold `M` in which the regular domain `D` is the half-space of
non-negative first coordinate restricts to a chart of `D` with values in this half-space.  The
point `x₀` of `D` is only the value of the inverse map outside the range of the chart.

Original citation: Lee, Introduction to Smooth Manifolds.
See more: standard notion (Robbin and Salamon, Introduction to Differential Topology, regular domains) -/
noncomputable def halfSpaceChart (h : Submanifold.IsBoundarySliceChart e D 0 ∅) (x₀ : D) :
    OpenPartialHomeomorph D (EuclideanHalfSpace n) where
  toFun x := (𝓡∂ n).symm (e x)
  invFun y := if hy : e.symm ((𝓡∂ n) y) ∈ D then ⟨e.symm ((𝓡∂ n) y), hy⟩ else x₀
  source := Subtype.val ⁻¹' e.source
  target := (𝓡∂ n) ⁻¹' e.target
  map_source' x hx := by
    rw [Set.mem_preimage, model_apply_symm h hx x.2]
    exact e.map_source hx
  map_target' y hy := by
    rw [Set.mem_preimage, dif_pos (symm_mem h hy)]
    exact e.map_target hy
  left_inv' x hx := by
    have h0 : e.symm ((𝓡∂ n) ((𝓡∂ n).symm (e x))) = x := by
      rw [model_apply_symm h hx x.2, e.left_inv hx]
    rw [dif_pos (h0.symm ▸ x.2)]
    exact Subtype.ext h0
  right_inv' y hy := by
    rw [dif_pos (symm_mem h hy), e.right_inv hy, (𝓡∂ n).left_inv]
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (𝓡∂ n).continuous
  continuousOn_toFun := (𝓡∂ n).continuous_symm.comp_continuousOn
    (e.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx)
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (e.symm.continuousOn.comp (𝓡∂ n).continuous.continuousOn fun y hy => hy).congr ?_
    intro y hy
    rw [Function.comp_apply, dif_pos (symm_mem h hy)]
    rfl

/-- The atlas that makes a regular domain `D` of a manifold of dimension `n` a manifold with
boundary: its charts, with values in the half-space of `ℝⁿ`, are the restrictions of all the charts
of `M` that carry `D` onto the half-space of non-negative first coordinate.

Original citation: Lee, Introduction to Smooth Manifolds.
See more: standard notion (Robbin and Salamon, Introduction to Differential Topology, regular domains)
Convention: the topology of `D` is the subspace topology. -/
@[reducible]
noncomputable def chartedSpace (hD : IsRegularDomain n D) :
    ChartedSpace (EuclideanHalfSpace n) D where
  atlas := {φ | ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (h : Submanifold.IsBoundarySliceChart e D 0 ∅) (x₀ : D), φ = halfSpaceChart h x₀}
  chartAt x := halfSpaceChart (hD.2 x x.2).choose_spec.2 x
  mem_chart_source x := (hD.2 x x.2).choose_spec.1
  chart_mem_atlas x := ⟨_, _, x, rfl⟩

end IsRegularDomain

end Published2
