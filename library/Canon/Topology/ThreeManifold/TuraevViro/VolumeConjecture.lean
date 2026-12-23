/-
The volume conjecture of Chen and Yang for the Turaev–Viro invariants of links.
-/
import Canon.Knot.LinkSimplicialVolume
import Canon.Knot.LinkTuraevViro
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Chen–Yang volume conjecture for links

The volume conjecture of Chen and Yang, in the form that Detcherry, Kalfagianni and Yang give it
for links: the Turaev–Viro invariants of the complement of a link `L` of the 3-sphere, taken at
the odd levels `r` and at the root of unity `exp(2πi/r)`, grow exponentially in `r`, and the rate
of growth, read off `(2π/r) log TV_r`, is `v₃ ‖L‖`, the simplicial volume of the link times the
volume of the regular ideal tetrahedron.

## Main definitions

* `TuraevViro.VolumeConjecture.root r`: the root of unity `exp(2πi/r)`.
* `TuraevViro.VolumeConjecture.oddLevels`: the odd levels tending to infinity, a filter on `ℕ`.
* `TuraevViro.VolumeConjecture.HasGrowthRate v V`: the numbers `v r`, at the odd levels `r`, have
  the growth rate `V`, that is, `(2π/r) log |v r|` tends to `V`.
* `TuraevViro.VolumeConjecture L`: the link `L` satisfies the conjecture: its Turaev–Viro
  invariants have the growth rate `v₃ ‖L‖`.  The conjecture of Chen and Yang is that every link
  of the 3-sphere does.
-/

open scoped Manifold Topology
open Metric Filter

namespace TuraevViro

namespace VolumeConjecture

/-- The root of unity `exp(2πi/r)`, as a unit of the complex numbers: a primitive `r`-th root of
unity for `r ≥ 1`, whose square is again a primitive `r`-th root of unity exactly when `r` is
odd. -/
noncomputable def root (r : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / r)) (Complex.exp_ne_zero _)

/-- The odd levels tending to infinity: the filter on `ℕ` in which a property holds when it holds
for all odd numbers from some number on. -/
def oddLevels : Filter ℕ :=
  atTop ⊓ 𝓟 {r : ℕ | Odd r}

/-- The numbers `v r`, read at the odd levels `r` only, have the *growth rate* `V`: they are
different from zero for all large odd `r`, and the numbers `(2π/r) log |v r|` tend to `V` as `r`
tends to infinity through the odd numbers.  So `|v r|` grows like `exp(r V / 2π)`.  A sequence
that vanishes at arbitrarily large odd levels has no growth rate, its logarithm being `-∞`
there. -/
def HasGrowthRate (v : ℕ → ℂ) (V : ℝ) : Prop :=
  (∀ᶠ r in oddLevels, v r ≠ 0) ∧
    Tendsto (fun r : ℕ => 2 * Real.pi / r * Real.log ‖v r‖) oddLevels (𝓝 V)


end VolumeConjecture

/-- The link `L` of the 3-sphere satisfies the **Chen–Yang volume conjecture for links**:

`lim (2π/r) log TV_r(S³ ∖ L; exp(2πi/r)) = v₃ ‖L‖`  as `r → ∞` through the odd integers.

The conjecture is that every link of the 3-sphere, with any number of components, split or not,
satisfies this.

In detail: there is a sequence `v` of complex numbers whose terms `v r` at all large odd levels
`r` are the Turaev–Viro invariants of `L` at `exp(2πi/r)`, and this sequence has the growth rate
`v₃ ‖L‖`.  The relation `Knot.Link.IsTuraevViroInvariant` holds for at most one number at each
level, so that the sequence is determined at the large odd levels; for odd `r` the square of
`q = exp(2πi/r)` is a primitive `r`-th root of unity.  The number `‖L‖` is the simplicial volume,
or Gromov norm, of the link, `Knot.Link.simplicialVolume`: the sum of the hyperbolic volumes of
the hyperbolic pieces of the torus decomposition of the complement, divided by `v₃`.  And `v₃` is
the volume of the regular ideal tetrahedron of hyperbolic 3-space, `Hyperbolic.v3`.

See more: detcherry-kalfagianni-yang-tv-volume p.19
Convention: the conjecture is carried as the property of one link that it asserts of all links of the 3-sphere; the invariants are given by the relation `Knot.Link.IsTuraevViroInvariant` and are asked to exist and to be non-zero at all large odd levels; the logarithm is that of the absolute value. -/
def VolumeConjecture {n : ℕ}
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : Prop :=
  ∃ v : ℕ → ℂ,
    (∀ᶠ r in VolumeConjecture.oddLevels,
      L.IsTuraevViroInvariant r (VolumeConjecture.root r) (v r)) ∧
    VolumeConjecture.HasGrowthRate v (Hyperbolic.v3 * L.simplicialVolume)

end TuraevViro
