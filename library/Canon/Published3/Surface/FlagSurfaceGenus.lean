import Canon.Published3.Surface.FlagSurfaceBoundary
import Mathlib.Data.Set.Card

/-!
# The Euler genus of a surface given by flags

The Euler genus of a connected closed surface is `2 - χ`, with `χ` the Euler characteristic: it is
`2 h` for a sphere with `h` handles and `c` for a sphere with `c` crosscaps.  This file adds it up
over the components of a surface given by flags.

## Main definitions

* `Published3.FlagSurface.eulerGenus`: the Euler genus.
* `Published3.FlagSurface.IsSpherical`: every component is a sphere.
-/

namespace Published3.FlagSurface

variable {Φ : Type*} [Finite Φ]

/-- The **Euler genus** of a surface given by flags, added up over its components: twice the number
of components, minus the Euler characteristic, minus the number of boundary components.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: standard notion (Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358,
§23.2, Glossary: Euler genus; Euler's formula)
Convention: the holes of a surface with boundary are filled with discs first, so a disc and an annulus have Euler genus zero. -/
noncomputable def eulerGenus (S : FlagSurface Φ) : ℤ :=
  2 * (Set.range S.component).ncard - S.eulerChar - Nat.card S.BoundaryComponent

/-- Every component of the surface is a **sphere**: the surface has no boundary, and its Euler genus
is zero.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: standard notion (Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358,
§23.2, Glossary: Euler genus; Euler's formula) -/
def IsSpherical (S : FlagSurface Φ) : Prop :=
  S.boundary = ∅ ∧ S.eulerGenus = 0

end Published3.FlagSurface
