/-
The geometric basis of the stated skein algebra of the bigon for the positive orientation of
its boundary.
-/
import Canon.Skein.Bigon

/-!
# The geometric basis `B(B; o₊)` of the bigon

The bigon `B` is the closed disc without two points of its boundary, here the strip
`[0, 1] × ℝ` of `Skein.Bigon.orientation`, with the left edge `{0} × ℝ` and the right edge
`{1} × ℝ`.  The positive orientation `o₊` of its boundary, the one induced by the orientation
of the surface, runs down the left edge and up the right edge.

For two sequences `η`, `μ` of `n` signs the diagram `β_{η, μ}` consists of `n` horizontal arcs
from the left edge to the right edge whose ends are ordered by height along `o₊` on each edge,
with the states `η` on the left edge and the states `μ` on the right edge, both listed in the
order of increasing height.  The geometric basis `B(B; o₊)` of the stated skein algebra of the
bigon consists of the classes of the diagrams `β_{η, μ}` with `η` and `μ` increasing, for the
order of the signs in which `-` is less than `+`.

## Main definitions

* `Skein.Bigon.geometricBasis R r`: the set `B(B; o₊)` of elements of the stated skein algebra
  `Skein.StatedSkein Skein.Bigon.orientation R r`.
* `Skein.Bigon.geometricBasis.diagram η μ`: the stated tangle `β_{η, μ}`.
* `Skein.Bigon.geometricBasis.diagrams`: the set of the diagrams `β_{η, μ}` with `η` and `μ`
  increasing.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The stated diagram `β_{η, μ}` of `n` horizontal arcs in the bigon, with the ends on each
edge ordered by height along the positive orientation of the boundary, which runs down the left
edge and up the right edge, and with the states `η` on the left edge and `μ` on the right edge,
both listed in the order of increasing height.  The arcs lie over the segments `[0, 1] × {j}`,
`j < n`; the arc over the level `j` ends at the height `j` on the right edge and at the height
`-j` on the left edge.  So the `k`-th right end from below is that of the arc at the level `k`,
with the state `μ k`, and the `k`-th left end from below is that of the arc at the level
`n - 1 - k`, with the state `η k`. -/
def geometricBasis.diagram {n : ℕ} (η μ : Fin n → ℤˣ) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ :=
  arcs.tangle (-1) (fun j => η j.rev) μ

/-- The increasingly stated diagrams among the `β_{η, μ}`: those of `n ≥ 0` arcs for which the
states increase with the height on both edges, that is, both sequences `η` and `μ` are
increasing for the order of the signs in which `-1` is less than `1`. -/
def geometricBasis.diagrams :
    Set (StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ) :=
  {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Monotone η ∧ Monotone μ ∧ T = geometricBasis.diagram η μ}

/-- The geometric basis `B(B; o₊)` of the stated skein algebra `S(B)` of the bigon `B`, for the
positive orientation `o₊` of the boundary of `B`, as a set of elements of `S(B)`.  The bigon is
the closed disc without two points of its boundary; it has a left edge and a right edge, and
`o₊` is the orientation of the boundary induced by that of the surface.  For `n ≥ 0` and two
sequences `η`, `μ` of `n` signs, `β_{η, μ}` is the stated diagram of `n` horizontal arcs from the
left edge to the right edge in which the ends on each edge are ordered by height along `o₊` and
carry the states `η` on the left edge and `μ` on the right edge, both listed in the order of
increasing height.  The basis is the set of the classes of the diagrams `β_{η, μ}` with `η` and
`μ` increasing, for the order of the signs in which `-` is less than `+`: the increasingly
stated, positively ordered diagrams of parallel arcs.

See more: costantino-le-stated-skein p.28
See more: costantino-le-stated-skein p.27
See more: costantino-le-stated-skein p.19
Convention: the bigon is the strip `Icc 0 1 × ℝ` with the orientation of the plane, its edges the lines over `0` and `1`, so `o₊` runs down the left edge and up the right edge; `R` is any commutative ring, the unit `r` the square root of `q`; the sign `-1` is the state `-`. -/
def geometricBasis (R : Type*) [CommRing R] (r : Rˣ) : Set (StatedSkein orientation R r) :=
  StatedSkein.mk orientation R r '' geometricBasis.diagrams

end Bigon

end Skein
