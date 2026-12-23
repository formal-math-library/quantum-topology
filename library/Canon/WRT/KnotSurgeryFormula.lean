/-
The surgery formula for the quantum SU(2) and SO(3) invariants of the manifold obtained by surgery
on a knot with positive framing.
-/
import Canon.LinkPoly.ColoredJonesRatio
import Canon.WRT.WittenRoot

/-!
# The surgery formula for the quantum `SU(2)` and `SO(3)` invariants

Let `K` be a knot in the 3-sphere with a positive integer framing and let `M` be the closed
3-manifold obtained by surgery on it.  For an integer `r ≥ 3` the quantum `SU(2)` invariant of `M`
is

`τ_r^{SU(2)}(M) = (∑_{n=1}^{r-1} [n] Q_n(U₊))⁻¹ ∑_{n=1}^{r-1} [n] Q_n(K)` at `q = exp(2πi/r)`,

where `Q_n` is the quantum invariant of a framed knot coloured by the irreducible representation
of dimension `n` of the quantum group of `sl₂`, the number `[n]` is the quantum integer and `U₊`
is the unknot with framing `1`.  For odd `r` the quantum `SO(3)` invariant `τ_r^{SO(3)}(M)` is
the same quotient with both sums taken over the odd `n` only.

Both are defined here by one relation, like the other invariants of this kind: a number is a
value of the invariant of `M` for `SU(2)` or for `SO(3)` when the formula gives it on a diagram
of some knot with positive framing on which surgery gives `M`.  The `SU(2)` values are the values
of `WRT.IsKirbyMelvinValue` computed on the diagrams of knots with positive framing.

## Main definitions

* `WRT.surgeryQuantumInteger r n`: the quantum integer `[n]` at `q = exp(2πi/r)`.
* `WRT.knotColoredJonesValue r D o f n`: the number `Q_n` of the diagram `D` of a knot with the
  framing `f`, at `q = exp(2πi/r)`.
* `WRT.knotSurgeryFormula r s D o f`: the quotient of the formula with the colours `n ∈ s`.
* `WRT.su2SurgeryFormula`, `WRT.so3SurgeryFormula`: the quotient with the colours `0 < n < r`,
  and with the odd ones among them.
* `WRT.IsPositiveKnotSurgeryDiagram D o f M oM`: the framed diagram `(D, f)` is a diagram of a
  knot with positive framing on which surgery gives `(M, oM)`.
* `WRT.IsKnotSurgeryFormulaValue so3 r M oM t`: the number `t` is a value of `τ_r^{SU(2)}(M)`,
  if `so3` is `false`, or of `τ_r^{SO(3)}(M)`, if `so3` is `true`.
-/

open scoped Manifold ContDiff Real
open Complex

noncomputable section

namespace WRT

/-- The quantum integer `[n] = (q^(n/2) - q^(-n/2)) / (q^(1/2) - q^(-1/2))` at `q = exp(2πi/r)`,
with `q^(1/2) = exp(πi/r)`. -/
def surgeryQuantumInteger (r n : ℕ) : ℂ :=
  (cexp (π * I / r) ^ n - cexp (-(π * I / r)) ^ n) / (cexp (π * I / r) - cexp (-(π * I / r)))

/-- The quantum invariant `Q_n` at `q = exp(2πi/r)` of the framed knot drawn by the diagram `D`
with the framing `f` on its component, coloured by the irreducible representation of dimension
`n`: it is `q^(p(n²-1)/4)`, where `p` is the framing, times the value of the coloured Jones
polynomial `LinkPoly.coloredJones D o n` of the knot at the variable `A = -q^(1/4)` of the
Kauffman bracket, where `q^(1/4) = exp(πi/(2r))`.  The coloured Jones polynomial is the invariant
of the knot with the framing `0`, with the value `[n]` on the unknot, and a full positive twist
of the framing multiplies `Q_n` by `q^((n²-1)/4)`. -/
def knotColoredJonesValue (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (n : ℕ) : ℂ :=
  (∏ c, cexp (π * I / (2 * r)) ^ (f c * ((n : ℤ) ^ 2 - 1))) *
    LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (wittenRoot r) (LinkPoly.coloredJones D o n)

/-- The number that the surgery formula gives at `q = exp(2πi/r)`, with the colours `n ∈ s`, on
the diagram `D` of a knot with the framing `f`:

`(∑_{n ∈ s} [n] Q_n(U₊))⁻¹ * ∑_{n ∈ s} [n] Q_n(K)`,

where `K` is the framed knot drawn by `D` with the framing `f` and `U₊` is the unknot with
framing `1`, drawn by the round circle. -/
def knotSurgeryFormula (r : ℕ) (s : Finset ℕ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) : ℂ :=
  (∑ n ∈ s, surgeryQuantumInteger r n *
      knotColoredJonesValue r LinkPoly.roundCircle LinkPoly.roundCircleOrientation (fun _ => 1)
        n)⁻¹ *
    ∑ n ∈ s, surgeryQuantumInteger r n * knotColoredJonesValue r D o f n

/-- The surgery formula for the quantum `SU(2)` invariant on a framed knot diagram: the quotient
`(∑_{n=1}^{r-1} [n] Q_n(U₊))⁻¹ * ∑_{n=1}^{r-1} [n] Q_n(K)` at `q = exp(2πi/r)`. -/
def su2SurgeryFormula (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) : ℂ :=
  knotSurgeryFormula r (Finset.Ioo 0 r) D o f

/-- The surgery formula for the quantum `SO(3)` invariant on a framed knot diagram: the quotient
`(∑_n [n] Q_n(U₊))⁻¹ * ∑_n [n] Q_n(K)` at `q = exp(2πi/r)`, both sums over the odd `n` with
`0 < n < r`. -/
def so3SurgeryFormula (r : ℕ) (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ) : ℂ :=
  knotSurgeryFormula r ((Finset.Ioo 0 r).filter Odd) D o f

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The framed diagram `(D, f)`, with the orientation `o` of the code, is a diagram of a knot in
the 3-sphere with a positive framing on which surgery gives the oriented manifold `(M, oM)`: the
diagram has one component, its framing is positive, and it is a surgery diagram of `(M, oM)`. -/
def IsPositiveKnotSurgeryDiagram (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (oM : Manifold.Orientation I M) : Prop :=
  Fintype.card D.Component = 1 ∧ (∀ c, 0 < f c) ∧ IsSurgeryDiagram D o f M oM

/-- The number `t` is a value of the quantum `SU(2)` invariant, if `so3` is `false`, or of the
quantum `SO(3)` invariant, if `so3` is `true`, of the oriented 3-manifold `(M, oM)`, given by the
surgery formula for a knot: there is a knot `K` in the 3-sphere with a positive framing on which
surgery gives `(M, oM)`, and

* for `SU(2)` and an integer `r ≥ 3`,
  `t = τ_r^{SU(2)}(M) = (∑_{n=1}^{r-1} [n] Q_n(U₊))⁻¹ * ∑_{n=1}^{r-1} [n] Q_n(K)`;
* for `SO(3)` and an odd integer `r ≥ 3`,
  `t = τ_r^{SO(3)}(M) = (∑_{0<n<r, n odd} [n] Q_n(U₊))⁻¹ * ∑_{0<n<r, n odd} [n] Q_n(K)`,
  both sums being taken over the odd integers `n` with `0 < n < r` only,

everything at `q = exp(2πi/r)`.  Here `[n] = (q^(n/2) - q^(-n/2)) / (q^(1/2) - q^(-1/2))`, the
number `Q_n(K)` is the quantum invariant of the framed knot `K` coloured by the irreducible
representation of dimension `n` of the quantum group of `sl₂`, its coloured Jones polynomial of
colour `n` with the framing taken into account, and `U₊` is the unknot with framing `1`.  The
knot is given by a diagram with one component, and the two quotients are computed by
`WRT.su2SurgeryFormula` and `WRT.so3SurgeryFormula`.

The `SO(3)` invariant is that of Kirby and Melvin.  There is no value for a manifold that is not
such a surgery, and `M` carries the orientation in which surgery on the oriented 3-sphere gives
it.  With `q^(1/4) = exp(πi/(2r))` the variable `v = A⁻⁴` of the coloured Jones polynomial is
`q⁻¹`.

See more: ohtsuki-problems-invariants p.99
See more: ohtsuki-problems-invariants p.99
Convention: a relation over such knots and diagrams (independence is a theorem); no value for `r < 3`, nor for `SO(3)` at even `r`; no default is reached: else the sums for `U₊` and `q^(1/2) - q^(-1/2)` are not zero; bracket variable `A = -exp(πi/(2r))`, a positive twist multiplies `Q_n` by `q^((n²-1)/4)`. -/
def IsKnotSurgeryFormulaValue (so3 : Bool) (r : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (oM : Manifold.Orientation I M) (t : ℂ) : Prop :=
  match so3 with
  | false => 3 ≤ r ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      IsPositiveKnotSurgeryDiagram D o f M oM ∧ t = su2SurgeryFormula r D o f
  | true => Odd r ∧ 3 ≤ r ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
      IsPositiveKnotSurgeryDiagram D o f M oM ∧ t = so3SurgeryFormula r D o f

end WRT

end
