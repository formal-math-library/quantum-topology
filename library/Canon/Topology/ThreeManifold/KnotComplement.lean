import Mathlib.GroupTheory.PresentedGroup
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Topology.ThreeManifold.Surgery

noncomputable section

open Topology
open scoped Manifold

instance fact_finrank_euclideanSpace_four :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by simp⟩

namespace FigureEightKnotGroup

def word : FreeGroup (Fin 2) :=
  (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹

def relator : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * word * (word * FreeGroup.of 1)⁻¹

end FigureEightKnotGroup

abbrev FigureEightKnotGroup : Type :=
  PresentedGroup {FigureEightKnotGroup.relator}
