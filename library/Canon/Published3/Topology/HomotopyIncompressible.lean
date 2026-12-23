/-
The loop condition of incompressible surfaces in its homotopy form.
-/
import Canon.Surface.Curve

/-!
# Incompressible up to homotopy

A surface in a 3-manifold is compressed by an embedded disc that meets it exactly along its
boundary circle, when this circle is essential in the surface.  Some authors call the circle
essential when it bounds no disc in the surface (`Manifold3.IsLoopIncompressible`), others when it
is not contractible there.  This file defines the second form of the condition.

## Main definition

* `Published3.IsHomotopyIncompressible S`: the boundary circle of every such disc is contractible
  in `S`.
-/

namespace Published3

/-- A subset `S` of a space `M` (a surface in a 3-manifold) is **incompressible up to homotopy**:
no embedded disc of `M` that meets `S` exactly along its boundary circle has a boundary that is
essential in `S`.  In detail, for every topological embedding `d` of the closed unit disc into `M`
such that the points of the disc sent into `S` are those of the unit circle, the image of the unit
circle is contractible in `S`, with the subspace topology of `S`.

Original citation: Hempel, 3-Manifolds.
See more: Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Section 9.3; Garden,
Tillmann, An invitation to Culler-Shalen theory in arbitrary characteristic, arXiv:2411.06859
See more: kindred-geometric-flyping p.5
Convention: stated for every subset of a topological space; the discs are topologically embedded; a sphere that bounds a ball and a disc that is parallel into the boundary of the 3-manifold are not excluded, as they are in the source. -/
def IsHomotopyIncompressible {M : Type*} [TopologicalSpace M] (S : Set M) : Prop :=
  ∀ d : Metric.closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding d →
    d ⁻¹' S = {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} →
    Surface.IsContractibleCurve (X := ↥S)
      (Subtype.val ⁻¹' (d '' {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}))

end Published3
