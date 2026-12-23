/-
The chord diagrams `Ω_ij` with one chord on numbered lines.
-/
import Canon.StrandChord.LinesAlgebra

/-!
# The chord diagrams `Ω_ij`

On `p` numbered lines there is, for two of the lines, the chord diagram with exactly one chord,
which joins these two lines.  Its class in the algebra of chord diagrams on the `p` lines is
written `Ω_ij`; on three lines these are the elements `Ω_12`, `Ω_13` and `Ω_23` from which the
Knizhnik–Zamolodchikov associator is built.

## Main definitions

* `StrandChord.LinesAlgebra.omega R i j`: the element `Ω_ij` of the algebra of chord diagrams on
  `p` lines over `R`.
-/

namespace StrandChord

namespace LinesAlgebra

/-- The element **`Ω_ij`** of the algebra of chord diagrams on `p` numbered lines, over `R`: the
class of the chord diagram with exactly one chord, which has one end point on the line `i` and
the other end point on the line `j`.  For `p = 3` and `i ≠ j` these are the three elements
`Ω_12 = Ω_21`, `Ω_13 = Ω_31` and `Ω_23 = Ω_32` of the algebra of chord diagrams on three
strands.

See more: le-murakami-universal-vk p.8
See more: le-murakami-universal-vk p.8
Convention: the lines are numbered from `0`, so that the source's `Ω_12`, `Ω_13`, `Ω_23` are the values at `(0, 1)`, `(0, 2)`, `(1, 2)`; any number `p` of lines, where the source has three, and any commutative ring of coefficients; for `i = j`, which the source excludes, the value is the class of the diagram whose one chord has both end points on the line `i`. -/
noncomputable def omega (R : Type*) [CommRing R] {p : ℕ} (i j : Fin p) : LinesAlgebra R p :=
  ChordAlgebra.of R (Fin p) (Diagram.chord i j)

end LinesAlgebra

end StrandChord
