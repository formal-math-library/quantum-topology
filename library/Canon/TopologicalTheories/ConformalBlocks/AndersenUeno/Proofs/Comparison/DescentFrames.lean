/-
The descent frames of the torus step.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.TorusJoin
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.DescentFrameExist

/-!
# The descent frames

Cuts which cross once on a surface of genus one do not separate, so both cut surfaces have
spheres for components and a marked point can be added away from the two curves.

## Main results

* `FarTopology.ConformalBlocks.nonempty_descentFrame`: the frame, as the torus step takes it.
-/

noncomputable section

open BordismB BordismB.MarkedSurface

namespace FarTopology.ConformalBlocks

/-- **A marked point can be added away from two cuts which cross once.** -/
theorem nonempty_descentFrame {S : MarkedSurface} (hc : ConnectedSpace S.surface.carrier)
    (hS : HasRankLE 1 S) (A B : SurfaceCut S) (h : CrossesOnce A.curve B.curve) :
    Nonempty (DescentFrame A B) := by
  obtain ⟨hA, hB⟩ := connectedSpace_source_of_crossesOnce A B h
  exact nonempty_descentFrame_of_hasRankLE hS A B (hasRankLE_source A hS)
    (hasRankLE_source B hS) h

end FarTopology.ConformalBlocks

end
