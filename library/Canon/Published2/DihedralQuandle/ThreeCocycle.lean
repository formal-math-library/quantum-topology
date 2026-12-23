/-
A three-cocycle of the dihedral quandle.
-/
import Mathlib.Algebra.Quandle
import Mathlib.Data.ZMod.Basic

/-!
# Mochizuki's cocycle of the dihedral quandle

The dihedral quandle of order `n` is `ℤ/n` with `x * y = 2 y - x`.  For an odd prime `n` its third
quandle cohomology with coefficients in `ℤ/n` has order `n`, and Mochizuki found a cocycle that
generates it.  The cocycle of this file has the same class and is defined for every `n`.  It gives
the shadow cocycle invariant of links whose arcs and regions are coloured by the dihedral quandle.

## Main definitions

* `Published2.DihedralQuandle.threeCocycle x y z`: the cocycle.
-/

namespace Published2.DihedralQuandle

/-- *Mochizuki's three-cocycle* of the dihedral quandle of order `n`, with values in `ℤ/n`:
`θ(x, y, z) = (x - y) (ȳ + w̄ - 2 z̄) / n` for `w = 2 z - y`, where a bar stands for the
representative between `0` and `n - 1`.  The integer in the second bracket is divisible by `n`, since
`y + w = 2 z`.

See more: standard notion (Mochizuki, Some calculations of cohomology groups of finite Alexander quandles; Inoue and Kabaya, Quandle homology and complex volume)
Convention: the elements of the quandle are those of `ℤ/n`; Mochizuki's own cocycle for an odd prime `n`, with the factor `(y ^ n + (2 z - y) ^ n - 2 z ^ n) / n`, differs from this one by a coboundary. -/
def threeCocycle {n : ℕ} [NeZero n] (x y z : ZMod n) : ZMod n :=
  (x - y) * (((y.val + (2 * z - y).val - 2 * z.val : ℤ) / n : ℤ) : ZMod n)

end Published2.DihedralQuandle
