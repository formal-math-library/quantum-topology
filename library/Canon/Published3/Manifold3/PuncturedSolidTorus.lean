/-
Linear maps of the solid torus without its core.
-/
import Canon.Lemmas.Torus.Automorphism
import Mathlib.Data.Matrix.Basic

/-!
# Linear maps of the punctured solid torus

The open solid torus `S¹ × ℂ` without its core circle `S¹ × {0}` is a product of the torus with the
half-line of radii: its points are `(u, r v)`, with `u` and `v` on the unit circle and `r > 0`.  An
integer matrix acts on the torus of the pairs `(u, v)`, hence on the punctured solid torus.  In a
Dehn surgery a new solid torus is glued in by such a map.

## Main definitions

* `Published3.PuncturedSolidTorus`: the open solid torus without its core.
* `Published3.PuncturedSolidTorus.linearMap A`: the map given by the integer matrix `A`.
-/

namespace Published3

/-- The open solid torus `S¹ × ℂ` without its core circle `S¹ × {0}`. -/
abbrev PuncturedSolidTorus : Type := {x : Circle × ℂ // x.2 ≠ 0}

namespace PuncturedSolidTorus

/-- The **linear map of the punctured solid torus** given by the integer matrix `A` with rows
`(a, b)` and `(c, d)`.  It acts on the circle factor and on the angular coordinate by `A` and keeps
the radius: the point `(u, r v)`, with `u` and `v` on the unit circle and `r > 0`, goes to
`(u ^ a * v ^ b, r * (u ^ c * v ^ d))`.  For a matrix of determinant `1` or `-1` it is a
homeomorphism.

See more: standard textbooks
Convention: the circle factor comes first, so that a column `(p, q)` stands for the curve that runs `p` times along the core and `q` times around it; the disc factor is the whole plane, and the map preserves each disc about the origin, because it keeps the radius. -/
noncomputable def linearMap (A : Matrix (Fin 2) (Fin 2) ℤ) (x : PuncturedSolidTorus) :
    PuncturedSolidTorus :=
  let y := Torus.linMap (A 0 0) (A 0 1) (A 1 0) (A 1 1) (x.1.1, Circle.exp x.1.2.arg)
  ⟨(y.1, ‖x.1.2‖ * y.2), mul_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 x.2))
    y.2.coe_ne_zero⟩

end PuncturedSolidTorus

end Published3
