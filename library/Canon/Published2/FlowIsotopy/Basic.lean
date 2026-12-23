/-
Subsets of a manifold moved onto each other by flows of vector fields.
-/
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# Subsets moved by flows

The time-one map of the flow of a smooth vector field is a diffeomorphism isotopic to the identity.
Two subsets of a manifold are related here when finitely many such maps, one after the other, carry
the first onto the second. The vector fields may be asked to vanish near a given set, so that the
motion fixes a neighbourhood of that set.

## Main definition

* `Published2.FlowIsotopy.IsFlowMovable I K U V`: flows of vector fields that vanish near `K` move
  `U` onto `V`.
-/

open scoped Manifold ContDiff Topology

namespace Published2.FlowIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The subset `U` of the smooth manifold `M` is *moved onto* `V` *by flows off* `K`: a finite
composition of time-one maps of flows of smooth vector fields carries `U` onto `V`, where every one
of the vector fields has a flow defined for all times and vanishes on a neighbourhood of the set
`K`. For `K = ∅` the last condition is empty.

See more: standard textbooks
Convention: the empty composition is allowed, so every set is moved onto itself; the fields need not have compact support, but their flows are complete; `φ t x` is the point reached from `x` at the time `t`. -/
inductive IsFlowMovable [T2Space M] (K U : Set M) : Set M → Prop
  /-- The set `U` is moved onto itself. -/
  | refl : IsFlowMovable K U U
  /-- A set onto which `U` is moved may be moved further by the flow `φ` of a vector field `X`. -/
  | flow {V : Set M} (h : IsFlowMovable K U V) (X : ∀ x : M, TangentSpace I x) (φ : ℝ → M → M)
      (smooth : ContMDiff I I.tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle I M))
      (flow_zero : ∀ x, φ 0 x = x) (isMIntegralCurve : ∀ x, IsMIntegralCurve (fun t => φ t x) X)
      (eq_zero : ∀ᶠ x in 𝓝ˢ K, X x = 0) : IsFlowMovable K U (φ 1 '' V)

end Published2.FlowIsotopy
