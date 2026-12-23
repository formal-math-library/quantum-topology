import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric

/-!
# The Lobachevsky function and the regular ideal tetrahedron

The Lobachevsky function expresses volumes of ideal polyhedra in hyperbolic three-space; the
volume of the regular ideal tetrahedron, all of whose dihedral angles are `π / 3`, is the unit in
which simplicial volume is compared with hyperbolic volume.
-/

noncomputable section

namespace Canon

/-- The Lobachevsky function: minus the integral from `0` to `θ` of `log |2 sin t|`.

-/
def lobachevsky (θ : ℝ) : ℝ := -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin t|

/-- The volume `v₃` of the regular ideal hyperbolic tetrahedron, whose three dihedral angles
are all `π / 3`: three times the value of the Lobachevsky function at that angle.

-/
def regularIdealTetrahedronVolume : ℝ := 3 * lobachevsky (Real.pi / 3)

end Canon
