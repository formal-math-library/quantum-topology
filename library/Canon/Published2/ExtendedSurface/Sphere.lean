/-
The 2-sphere as an extended surface.
-/
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.SphereLagrangian

/-!
# The extended 2-sphere

An extended surface is a closed oriented surface with a Lagrangian subspace of its first
cohomology.  The first cohomology of the 2-sphere vanishes, so the 2-sphere is an extended surface
in one way only.

## Main definition

* `Published2.ExtendedSurface.sphere`: the 2-sphere as an extended surface.
-/

open BordismB

noncomputable section

namespace Published2.ExtendedSurface

/-- The 2-sphere as an extended surface: the unit sphere of `ℝ³`, oriented as the boundary of the
unit ball, with the zero subspace of its first real cohomology as Lagrangian subspace.  As this
cohomology vanishes, the zero subspace is also the whole cohomology, and there is no other choice.

See more: standard textbooks
Convention: the unit sphere about the origin, outward normal first; no marked points. -/
def sphere : BordismB.ExtendedSurface where
  surface := ClosedOrientedManifold.sphere 2
  lagrangian := ⊥
  isLagrangian := ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥

end Published2.ExtendedSurface
