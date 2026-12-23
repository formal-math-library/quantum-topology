import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Basic
import Canon.GroupTheory.SpecificGroups.BinaryPolyhedral

noncomputable section

open Metric Real
open scoped Quaternion

namespace Quaternion

/-- The *binary group* `Γ̃` of a subgroup `Γ ≤ SO(3)` is the preimage of `Γ` under the double cover
`SU(2) → SO(3) = SU(2)/{±1}`, i.e. the lift of `Γ` to `SU(2)`. It contains `{±1}`, the kernel of
the cover, and `Γ̃/{±1} ≅ Γ`. The lifts of `ℤ_N`, `D_N`, `T`, `O` and `I` are the binary
polyhedral groups. Here `SU(2)` is `unitary ℍ[ℝ]` and `SO(3)` is `unitary ℍ[ℝ] ⧸ center`.
The preimage is taken along the quotient map itself, so no representative of a class in `SO(3)`
is chosen: both lifts `±u` of a rotation in `Γ` lie in `Γ̃`.
See more: Dijkgraaf, A geometrical approach to two-dimensional conformal field theory (thesis),
§6.2, unnumbered, prose, p. 99.
Catalogue: qt-def-binary-polyhedral-group. -/
def binaryGroup (Γ : Subgroup (unitary ℍ[ℝ] ⧸ Subgroup.center (unitary ℍ[ℝ]))) :
    Subgroup (unitary ℍ[ℝ]) :=
  Γ.comap (QuotientGroup.mk' (Subgroup.center (unitary ℍ[ℝ])))

end Quaternion

/-- The *Poincaré homology sphere* (Poincaré dodecahedral space) `I*\S³`: the orbit space of the
unit quaternions `S³ = sphere (0 : ℍ[ℝ]) 1` under left multiplication `x ↦ g x` by the binary
dodecahedral group `I* = Quaternion.binaryIcosahedralGroup` (order 120), the preimage in `S³` of
the rotation group of the dodecahedron. It has the quotient topology.
See more: thurston-gt3m-notes, p. 338, prose.
Catalogue: qt-def-poincar-homology-sphere. -/
abbrev PoincareHomologySphere : Type :=
  MulAction.orbitRel.Quotient Quaternion.binaryIcosahedralGroup (sphere (0 : ℍ[ℝ]) 1)

namespace ChernSimons

/-- Witten's function `F(ξ; h, k, t) = ½(ξ - k)² + t · (h/2π²) · Q(πξ/h)` for a real polynomial
`Q`, a positive integer `k` and a nonzero real parameter `h`. It is a polynomial in `ξ` whose
coefficients are power series in the formal variable `t`.
See more: teleman-five-lectures-tft, equation (2.1).
Catalogue: qt-con-witten-s-critical-point-power-series-k-t. -/
def wittenPotential (Q : Polynomial ℝ) (h : ℝˣ) (k : ℕ+) : Polynomial (PowerSeries ℝ) :=
  Polynomial.C (PowerSeries.C (1 / 2 : ℝ)) *
      (Polynomial.X - Polynomial.C (PowerSeries.C ((k : ℕ) : ℝ))) ^ 2 +
    Polynomial.C (PowerSeries.X * PowerSeries.C ((h : ℝ) / (2 * π ^ 2))) *
      (Q.map PowerSeries.C).comp (Polynomial.C (PowerSeries.C (π / (h : ℝ))) * Polynomial.X)

/-- *Witten's critical-point series* `ξ(k, t) ∈ ℝ⟦t⟧`: the critical point in `ξ` of
`F(ξ; h, k, t)` (`ChernSimons.wittenPotential`), expanded in `t` around the minimum
`ξ(k, 0) = k` of `F(ξ; h, k, 0) = ½(ξ - k)²`. The equation `∂F/∂ξ = 0` reads
`ξ = k - t · (1/2π) · Q'(πξ/h)`, so `ξ ↦ ξ - ∂F/∂ξ(ξ)` is a contraction for the `t`-adic
topology. Its `(n + 1)`-st iterate from `k` is correct modulo `t^{n+1}`, and the `t^n`
coefficient of `ξ(k, t)` is read off there.
See more: teleman-five-lectures-tft, equation (2.1).
Catalogue: qt-con-witten-s-critical-point-power-series-k-t. -/
def wittenCriticalPoint (Q : Polynomial ℝ) (h : ℝˣ) (k : ℕ+) : PowerSeries ℝ :=
  PowerSeries.mk fun n => PowerSeries.coeff n
    ((fun ξ => ξ - (Polynomial.derivative (wittenPotential Q h k)).eval ξ)^[n + 1]
      (PowerSeries.C ((k : ℕ) : ℝ)))

end ChernSimons
