/-
Surfaces embedded in a locally flat way in `4`-manifolds that may have boundary.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Local flatness of embedded surfaces, relative to a boundary

Given a space `X` and a subset `B` in the role of its boundary, `IsLocallyFlatEmbedding B ι`
states that `ι` embeds its source topologically in `X`, as a locally flat subset of dimension two
in dimension four. There are two local pictures. Away from `B`, the space together with the image
is modelled on `ℝ⁴` with the plane `ℝ² × 0`. At a point of `B`, it is modelled on a closed
half-space containing a half-plane whose edge is a line in the bounding hyperplane, and `B`
corresponds to that hyperplane.

The file `Canon.Topology.Knot.Concordance.Topological` applies this to the cylinders that make up
a topological concordance.
-/

open Set Topology

/-- Local flatness of a map `ι : S → X` relative to a subset `B` of `X`. The map has to be a
topological embedding, and each point `x` in its image must lie in some open set `W` of `X` that
admits a homeomorphism `e` to a standard model, under which the part of the image of `ι` inside
`W` corresponds exactly to a standard surface.

* For `x` outside `B`, the standard model is all of `ℝ⁴`, and the surface is the coordinate plane
  `y₂ = y₃ = 0`.
* For `x` in `B`, the standard model is the half-space of those `y` in `ℝ⁴` with `y₃ ≥ 0`, and the
  surface is the half-plane cut out of it by `y₁ = y₂ = 0`. Here `e` must also take the part of
  `B` inside `W` exactly to the bounding hyperplane `y₃ = 0`. -/
def IsLocallyFlatEmbedding {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    (B : Set X) (ι : S → X) : Prop :=
  IsEmbedding ι ∧ ∀ x ∈ range ι,
    (x ∉ B →
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        ∃ e : W ≃ₜ EuclideanSpace ℝ (Fin 4),
          e '' {w | (w : X) ∈ range ι} = {y | y 2 = 0 ∧ y 3 = 0}) ∧
    (x ∈ B →
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
        ∃ e : W ≃ₜ {y : EuclideanSpace ℝ (Fin 4) // 0 ≤ y 3},
          e '' {w | (w : X) ∈ range ι} = {y | y.1 1 = 0 ∧ y.1 2 = 0} ∧
          e '' {w | (w : X) ∈ B} = {y | y.1 3 = 0})
