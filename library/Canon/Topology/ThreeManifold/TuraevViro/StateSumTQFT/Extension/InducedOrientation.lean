import Canon.Topology.OrientationPreserving
import Canon.Topology.ThreeManifold.TuraevViro.StateSumTQFT

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace OrderedTriangulation

variable {M : Type u} [TopologicalSpace M] {T : OrderedTriangulation M}

/-- The affine parametrisation `t ↦ v₀ + Σ_i t_i (v_{i+1} - v₀)` of the affine span of the
`k`-simplex `σ` with vertices `v₀ < ⋯ < v_k`; the open simplex is `{t | 0 < t_i, Σ_i t_i < 1}`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §9.2, unnumbered
(TQFT extension remark) (auxiliary; the printed notion is `SixjStateSum.StateSumTQFT`).
Catalogue: qt-con-tqft-extension-of-the-state-sum-invariant. -/
def Simplex.affineChart {k : ℕ} (σ : T.Simplex k) (t : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin T.N) :=
  T.vertex (σ.1 0) + ∑ i : Fin k, t i • (T.vertex (σ.1 i.succ) - T.vertex (σ.1 0))

/-- The map `t ↦ h(v₀ + Σ_i t_i (v_{i+1} - v₀))` of the `k`-simplex `σ` into `M`, `h : |K| ≃ₜ M`
the homeomorphism of the triangulation; off the polyhedron `|K|` it is the image of `v₀`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §9.2, unnumbered
(TQFT extension remark) (auxiliary; the printed notion is `SixjStateSum.StateSumTQFT`).
Catalogue: qt-con-tqft-extension-of-the-state-sum-invariant. -/
def Simplex.toSpace {k : ℕ} (σ : T.Simplex k) (t : EuclideanSpace ℝ (Fin k)) : M :=
  haveI := Classical.propDecidable
  if h : σ.affineChart t ∈ T.complex.space then T.homeo ⟨σ.affineChart t, h⟩
  else T.homeo ⟨T.vertex (σ.1 0), T.complex.vertices_subset_space
    (by simp only [vertex, Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
        exact Subtype.prop _)⟩

variable {W : Type u} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 2).prod (𝓡∂ 1)) 1 W]

/-- The coherent orientation `o` of the ordered triangulation `T` of the 3-manifold `W` is the
one induced by the tangent orientation `oW`: a tetrahedron `σ = v₀ < v₁ < v₂ < v₃` has the sign `+1`
if its map into `W` preserves orientation, and `-1` if it reverses orientation.

The homeomorphism of a triangulation need not be differentiable, so this is read from the local
degree: at every point `t` of the open standard simplex there is a basis `b` of the tangent space of
`W` in whose coordinates the map, in the chart at the image of `t`, has local degree one at `t`, and
`b` is positive for `oW` iff `o` gives `σ` the sign `+1`. Where the map has an invertible
derivative, the images of the edges `v_{i+1} - v₀` are such a basis.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §9.2, unnumbered
(TQFT extension remark) (auxiliary; the printed notion is `SixjStateSum.StateSumTQFT`).
Catalogue: qt-con-tqft-extension-of-the-state-sum-invariant. -/
def IsInducedOrientation (T : OrderedTriangulation W) (o : T.Orientation)
    (oW : TangentOrientation ((𝓡 2).prod (𝓡∂ 1)) W 3) : Prop :=
  ∀ (σ : T.Simplex 3) (t : EuclideanSpace ℝ (Fin 3)), (∀ i, 0 < t i) → ∑ i, t i < 1 →
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace ((𝓡 2).prod (𝓡∂ 1)) (σ.toSpace t)),
      IsOrientationPreservingAt (fun x => WithLp.toLp 2
        (b.equivFun (extChartAt ((𝓡 2).prod (𝓡∂ 1)) (σ.toSpace t) (σ.toSpace x)))) t ∧
      (b.orientation = oW.toFun (σ.toSpace t) ↔ o.sign σ = 1)

end OrderedTriangulation
