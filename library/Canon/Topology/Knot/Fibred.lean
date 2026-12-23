import Canon.Topology.FiberBundle.Classical
import Canon.Geometry.Manifold.Topological
import Canon.Geometry.Hyperbolic.KnotComplement
import Mathlib.Analysis.Complex.Circle

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace SphereKnot

def IsFibred (f : Circle → 𝕊³) : Prop :=
  Nonempty (KnotTube f) ∧
    ∃ (F : Type) (_ : TopologicalSpace F) (p : ↥(Set.range f)ᶜ → Circle),
      Topology.IsManifoldWithBoundary 2 F ∧ ConnectedSpace F ∧ Bundle.IsFiberBundle F p

end SphereKnot
