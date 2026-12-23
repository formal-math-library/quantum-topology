import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorCochain

/-!
# The classes of a surface with boundary that vanish on the boundary

For a bordism `W` of one-manifolds these classes make up the first real cohomology of the surface
with its boundary circles capped by discs.

## Main definitions

* `Canon.Bordism.interiorCohomology W`.
-/

noncomputable section

namespace Canon.Bordism

variable {X Y : ClosedOrientedManifold 1} (W : Bordism X Y)

/-- The first real cohomology classes of a surface with boundary that vanish on all of the
boundary.


-/
def interiorCohomology : Submodule ℝ (RealFirstCohomology W.carrier) :=
  LinearMap.ker (RealFirstCohomology.map W.boundaryInclusion)

variable {W}

theorem mem_interiorCohomology {u : RealFirstCohomology W.carrier} :
    u ∈ W.interiorCohomology ↔ RealFirstCohomology.map W.boundaryInclusion u = 0 :=
  Iff.rfl

end Canon.Bordism

end
