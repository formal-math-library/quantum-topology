/-
Locally flat discs with normal bundles in 4-manifolds, and the framings of their boundaries.
-/
import Canon.TopologicalFour.Immersion.ClosedDisc
import Canon.TopologicalFour.Immersion.NormalFraming
import Mathlib.Topology.UnitInterval

/-!
# Discs with normal bundles

A topological disc in a 4-manifold has a normal bundle when its embedding extends to an open
embedding of `D² × ℝ²`; the disc is then locally flat and properly embedded.  The normal bundle
frames the boundary circle in the boundary 3-manifold, and so does a normal framing of an
immersed disc with the same boundary.

## Main definitions

* `TopologicalFour.IsDiscWithNormalBundle d e`: `e` is a normal bundle of the embedded disc `d`.
* `TopologicalFour.InducesSameFraming f e`: `e` gives the boundary circle of the immersed disc
  `f` the framing that `f` gives it.
-/

open scoped Manifold ContDiff
open Topology

namespace TopologicalFour

variable {M : Type*} [TopologicalSpace M]

/-- The disc `d` is a *locally flat topologically embedded disc with normal bundle* `e`: the map
`e : D² × ℝ² → M` is an open embedding that restricts to `d` on `D² × 0`.  In a 4-manifold with
boundary `d` is then an embedding whose image is a properly embedded locally flat disc, meeting
the boundary exactly in the image of the unit circle.

See more: standard textbooks
Convention: a normal bundle is trivialised, as every bundle over the disc is, and is given by an open embedding of the whole product `D² × ℝ²`. -/
def IsDiscWithNormalBundle (d : ClosedDisc → M)
    (e : ClosedDisc × EuclideanSpace ℝ (Fin 2) → M) : Prop :=
  IsOpenEmbedding e ∧ ∀ x, e (x, 0) = d x

variable [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The tube `e : D² × ℝ² → M` *induces the same framing* on the boundary circle of the immersed
disc `f` as `f` does: for some normal framing `F` of `f` and some `δ > 0`, the restrictions of
`e` and of `F` to the product of the unit circle with the closed `δ`-disc are isotopic through
embeddings into the boundary of `M` that keep the core circle on the boundary of `f`.

See more: standard textbooks
Convention: a framing of a circle in the boundary is an embedded tube up to isotopy fixing the core; the framing induced by an immersed disc is that of one of its normal framings, which all give the same framing up to reflecting the fibre. -/
def InducesSameFraming (f : ClosedDisc → M)
    (e : ClosedDisc × EuclideanSpace ℝ (Fin 2) → M) : Prop :=
  ∃ F : ClosedDisc × EuclideanSpace ℝ (Fin 2) → M,
    IsNormalFraming (𝓡∂ 2) (𝓡∂ 4) f F ∧
    ∃ δ : ℝ, 0 < δ ∧
      ∃ h : C(unitInterval × ({x : ClosedDisc // (𝓡∂ 2).IsBoundaryPoint x} ×
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ), M),
        (∀ t, IsEmbedding fun p => h (t, p)) ∧
        (∀ t p, h (t, p) ∈ (𝓡∂ 4).boundary M) ∧
        (∀ t p, (p.2 : EuclideanSpace ℝ (Fin 2)) = 0 → h (t, p) = f p.1.1) ∧
        (∀ p, h (0, p) = e (p.1.1, p.2)) ∧
        ∀ p, h (1, p) = F (p.1.1, p.2)

end TopologicalFour
