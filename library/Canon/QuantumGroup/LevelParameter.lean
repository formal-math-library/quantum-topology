/-
The root of unity of a quantum group at an integer level.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Canon.QuantumInvariant.WeightForm

/-!
# The root of unity of a quantum group at a level

Two parameters belong to a simple Lie algebra at the level `k`.  With `h^∨` the dual Coxeter
number and `d` the lacing number, the quantum group is written in
`q = exp (π i / (d (k + h^∨)))`, of order `2 d (k + h^∨)`.  Its R-matrix needs the powers
`q ^ (x, y)` for weights `x` and `y`, whose exponents have as denominator the determinant `D` of
the Cartan matrix, the index of the root lattice in the weight lattice.  So it is written in a
root `s` with `q = s ^ D`, of order `2 D d (k + h^∨)`.  This file defines that root; `q` is
obtained from it as `C.levelRMatrixRoot k ^ C.index`.

* `QuantumGroup.CartanDatum.levelRMatrixRoot C k`: the root `s = exp (π i / (D d (k + h^∨)))` of
  the Cartan datum `C` at the level `k`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The parameter `s` of the R-matrix of a quantum group at the level `k`, a non-zero complex
number: the `D`-th root of `q = exp (π i / (d (k + h^∨)))` of least positive argument, where
`h^∨` is the dual Coxeter number, `d` the lacing number and `D` the determinant of the Cartan
matrix, which is the index of the root lattice in the weight lattice.  It is a root of unity of
order `2 D d (k + h^∨)`, and `q = s ^ D`, so that `q ^ (x, y) = s ^ (D (x, y))` for weights `x`
and `y`.

See more: sawin-roots-of-unity p.3
See more: habiro-le-unified-simple-lie p.90
Convention: outside simple data the same formula is a default, `1` where `d` or `D` is zero; the level `0` is allowed. The value is the root `s` with `q = s^D` (Sawin's `L` is `D`, his `D` is `d`), not `q` itself: the `D`-th root of least positive argument. The `k` of Habiro and Lê is `k + h^∨`. -/
noncomputable def levelRMatrixRoot (k : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I /
    (C.lacingNumber * (k + C.dualCoxeterNumber)) / C.index)) (Complex.exp_ne_zero _)

end CartanDatum

end QuantumGroup
