/-
The growth rates of the Turaev–Viro invariants at the odd levels.
-/
import Canon.TuraevViro.InvariantOdd
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-!
# Growth rates of the Turaev–Viro invariants

Detcherry and Kalfagianni measure how fast the invariants `TV_r(M)`, taken at `q = e^{2πi/r}`,
grow with the odd level `r`: the numbers `LTV(M)` and `lTV(M)` are the upper and the lower limit
of `(2π/r) log |TV_r(M)|` as `r` runs through the odd integers.  They are extended real numbers,
with `log 0 = -∞`.

## Main definitions

* `TuraevViro.GluedTetrahedra.upperGrowthRate T`: the number `LTV(M)`, computed on `T`.
* `TuraevViro.GluedTetrahedra.lowerGrowthRate T`: the number `lTV(M)`, computed on `T`.

The helpers `TuraevViro.levelRate`, `TuraevViro.upperRate` and `TuraevViro.lowerRate` are the
same operations on a sequence of complex numbers indexed by the levels.
-/

open Filter
open scoped ENNReal

namespace TuraevViro

/-- The number `(2π/r) log |v r|` of a sequence `v` at the level `r`, an extended real number,
equal to `-∞` where `v r = 0` and `r ≠ 0`. -/
noncomputable def levelRate (v : ℕ → ℂ) (r : ℕ) : EReal :=
  ((2 * Real.pi / r : ℝ) : EReal) * ENNReal.log ‖v r‖ₑ

/-- The upper limit of `(2π/r) log |v r|` as `r` tends to infinity through the odd numbers. -/
noncomputable def upperRate (v : ℕ → ℂ) : EReal :=
  limsup (levelRate v) (atTop ⊓ 𝓟 {r : ℕ | Odd r})

/-- The lower limit of `(2π/r) log |v r|` as `r` tends to infinity through the odd numbers. -/
noncomputable def lowerRate (v : ℕ → ℂ) : EReal :=
  liminf (levelRate v) (atTop ⊓ 𝓟 {r : ℕ | Odd r})

namespace GluedTetrahedra

/-- The upper growth rate `LTV(M)` of the Turaev–Viro invariants of a compact oriented
3-manifold `M`, computed on a triangulation `T` of `M`, which may be ideal or partially ideal:

`LTV(M) = limsup (2π/r) log |TV_r(M; e^{2πi/r})|`,

the upper limit as `r` runs through the odd integers tending to infinity.  It is an extended real
number, and `log 0 = -∞`.

See more: detcherry-kalfagianni-gromov-norm p.2
Convention: read off a given triangulation through `invariantOdd` (that it depends on `M` only is the invariance theorem); values in `EReal` with `log 0 = -∞`. -/
noncomputable def upperGrowthRate {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M) :
    EReal :=
  upperRate T.invariantOdd

/-- The lower growth rate `lTV(M)` of the Turaev–Viro invariants of a compact oriented
3-manifold `M`, computed on a triangulation `T` of `M`, which may be ideal or partially ideal:

`lTV(M) = liminf (2π/r) log |TV_r(M; e^{2πi/r})|`,

the lower limit as `r` runs through the odd integers tending to infinity.  It is an extended real
number, and `log 0 = -∞`.

See more: standard textbooks
See more: detcherry-kalfagianni-gromov-norm p.2
Convention: read off a given triangulation through `invariantOdd` (that it depends on `M` only is the invariance theorem); values in `EReal` with `log 0 = -∞`. -/
noncomputable def lowerGrowthRate {M : Type} [TopologicalSpace M] (T : GluedTetrahedra M) :
    EReal :=
  lowerRate T.invariantOdd

end GluedTetrahedra

end TuraevViro
