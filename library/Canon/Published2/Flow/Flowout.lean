/-
The flowout of a set along a flow, and flow boxes.
-/
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Flowouts and flow boxes

A flow on a space `M` carries every point of a set `S` along its orbit. The map `S × ℝ → M` that
records this motion is the flowout of `S`. Where it is an embedding for a short time, its image is
a flow box: there the flow is, in the coordinates of `S × ℝ`, the translation of the second factor.

## Main definitions

* `Published2.Flow.flowout φ S`: the flowout `(y, t) ↦ φ_t(y)` of the set `S`.
* `Published2.Flow.IsFlowBox φ D s B`: the set `B` is the flow box of half-length `s` with the
  cross-section `D`.
-/

namespace Published2.Flow

open Set Topology

variable {M : Type*} [TopologicalSpace M]

/-- The **flowout** of a set `S` along a flow `φ` that is defined for all times: the map from
`S × ℝ` to the space of the flow that carries `(y, t)` to `φ_t(y)`, the place of the point `y` after
the time `t`.

See more: standard textbooks -/
def flowout (φ : Flow ℝ M) (S : Set M) (q : S × ℝ) : M :=
  φ q.2 q.1

/-- The set `B` is the **flow box** of the flow `φ` with the cross-section `D` and the half-length
`s > 0`: the flowout of `D` maps `D × [-s, s]` homeomorphically onto `B`.

See more: standard textbooks
Convention: closed box, with the cross-section, which may be any set, in the middle. -/
structure IsFlowBox (φ : Flow ℝ M) (D : Set M) (s : ℝ) (B : Set M) : Prop where
  /-- The half-length is positive. -/
  pos : 0 < s
  /-- For times in `[-s, s]` the flowout of the cross-section is an embedding. -/
  isEmbedding : IsEmbedding ((univ ×ˢ Icc (-s) s).domRestrict (flowout φ D))
  /-- The flow box consists of the points that the cross-section reaches in these times. -/
  image_eq : flowout φ D '' (univ ×ˢ Icc (-s) s) = B

end Published2.Flow
