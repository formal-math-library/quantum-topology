/-
The topology of the cover of `ℂ ∖ {0, 1}` by flattenings.
-/
import Canon.RingTheory.KTheory.FlattenedBloch

/-!
# The topology of the flattenings

The flattenings `(z; p, q)` are the points of Neumann's cover of `ℂ ∖ {0, 1}`, the Riemann surface
of the functions `log z + p π i` and `-log (1 - z) + q π i`. It has four components, one for each
pair of parities, and is topologised as a subspace of `ℂ²` by these two functions.

## Main definitions

* `FlattenedBloch.Flattening.instTopologicalSpace`: the topology of the cover.
-/

namespace FlattenedBloch

/-- The topology of Neumann's cover `Ĉ` of `ℂ ∖ {0, 1}`, whose points are the flattenings
`(z; p, q)`. It is the topology of the space that Neumann glues from copies `P × {(p, q)}` of the
split plane, by `FlattenedBloch.Flattening.exists_homeomorph_gluedPlanes`. The cover is the Riemann
surface of the many-valued function `(log z + p π i, -log (1 - z) + q π i)`, and has the topology of
a subspace of `ℂ²` by these two log-parameters.

See more: neumann-extended-bloch-group p.4
Convention: the space glued there from copies of the slit plane, as a subspace of `ℂ²`. A point over a slit is named by the principal logarithms, so from above over `(-∞, 0)` and from below over `(1, ∞)`. -/
noncomputable instance Flattening.instTopologicalSpace : TopologicalSpace Flattening :=
  .induced (fun F => (F.logParam 0, F.logParam 1)) inferInstance

end FlattenedBloch
