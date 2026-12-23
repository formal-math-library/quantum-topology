/-
The Bloch-Wigner dilogarithm.
-/
import Canon.Skein.Cluster.FockGoncharov.Polygon

/-!
# The Bloch–Wigner dilogarithm

* `Published2.IdealTetrahedron.blochWigner`: the function `D(z) = Im Li₂(z) + arg (1 - z) log |z|`,
  the signed volume of the ideal tetrahedron of shape `z`.
-/

namespace Published2.IdealTetrahedron

/-- The Bloch–Wigner dilogarithm `D(z) = Im Li₂(z) + arg (1 - z) log |z|` of a complex number. The
second summand makes up for the jump of the dilogarithm along the half-line from `1` to infinity.

See more: dimofte-garoufalidis-quantum-content-gluing p.3
See more: neumann-yang-bloch-invariants-hyperbolic p.13
Convention: principal values are taken of the argument and of the dilogarithm; at the points `0` and `1`, which the sources leave out, the value is `0`, the limit. -/
noncomputable def blochWigner (z : ℂ) : ℝ :=
  Complex.blochWigner z

end Published2.IdealTetrahedron
