/-
The SO(3) Reshetikhin–Turaev invariant of closed oriented 3-manifolds at odd levels, by the
Kauffman bracket of a surgery diagram coloured by the Kirby colour.
-/
import Canon.WRT.Invariant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The SO(3) Reshetikhin–Turaev invariant at odd levels

For an odd integer `r ≥ 3` the Kauffman bracket at the `2r`-th root of unity `A = exp(π i / r)`
gives an invariant of closed oriented 3-manifolds.  It is computed from a surgery diagram: every
component of the framed link is coloured by `μω_r`, the Kirby colour `ω_r` times a constant `μ`,
the bracket of the coloured framed diagram is taken, and the result is corrected by a power of the
value of `μω_r` on the unknot with framing `1` and multiplied by `2μ`, the value of the 3-sphere.

## Main definitions

* `WRT.IsSO3Value r M oM z`: the complex number `z` is the value at level `r` of the invariant on
  the oriented manifold `(M, oM)`, computed from some surgery diagram.
-/

open scoped Manifold ContDiff

open Complex

namespace WRT

/-- The root of unity `A = exp(π i / r)`, as a unit of `ℂ`. -/
noncomputable def IsSO3Value.root (r : ℕ) : ℂˣ :=
  Units.mk0 (cexp (Real.pi * I / r)) (Complex.exp_ne_zero _)

/-- The constant `μ = sin(2π/r) / √r` of level `r`. -/
noncomputable def IsSO3Value.mu (r : ℕ) : ℝ :=
  Real.sin (2 * Real.pi / r) / Real.sqrt r

/-- The number `η' κ^(-σ) ⟨μω, …, μω⟩_D` attached at level `r` to a diagram `D` with integers `f`
on its components, at `A = exp(π i / r)`.  Here `μ = sin(2π/r) / √r` and `η' = 2μ`; `ω` is the
Kirby colour `ω_r`; `⟨μω, …, μω⟩_D` is the bracket of the framed link drawn by `D`, the component
`c` having framing `f c`, with every component coloured by `μω`; `κ = ⟨μω⟩_{U₊}` is the value of
`μω` on the unknot with framing `1`; and `σ` is the signature of the linking matrix of the framed
link, whose diagonal entries are the framings. -/
noncomputable def IsSO3Value.diagramValue (r : ℕ) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) : ℂ :=
  ((2 * IsSO3Value.mu r : ℝ) : ℂ) *
    ((IsSO3Value.mu r : ℂ) *
        colouredStabilizer (IsSO3Value.root r) (Finset.range (r - 1)) 1) ^
      (-((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature) *
    ((IsSO3Value.mu r : ℂ) ^ Fintype.card D.Component *
      colouredSum (IsSO3Value.root r) (Finset.range (r - 1)) D o f)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The complex number `z` is a value of the SO(3) Reshetikhin–Turaev invariant of the oriented
3-manifold `(M, oM)`, for an odd integer `r ≥ 3`, at the root of unity `A = exp(π i / r)`, so that
`q = A² = exp(2π i / r)`: there is a diagram `D`, with integers `f` on its components, of a framed
link `L` in the 3-sphere on which surgery gives `(M, oM)`, such that
`z = η' κ^(-σ(L)) ⟨μω, …, μω⟩_L`.  Here `ω = ∑_{i=0}^{r-2} ⟨e_i⟩ e_i` is the Kirby colour,
`μ = sin(2π/r) / √r` and `η' = 2μ`, the number `⟨μω, …, μω⟩_L` is the Kauffman bracket at `A` of
the framed link `L` with every component coloured by `μω`, `κ = ⟨μω⟩_{U₊}` is its value on the
unknot with framing `1`, and `σ(L)` is the signature of the linking matrix of `L`.  For even `r`
and for `r < 3` there is no value.

See more: detcherry-kalfagianni-yang-tv-volume p.7
See more: chen-yang-volume-conjectures-rt-tv p.15
Convention: a relation through any surgery diagram (independence of the diagram is a theorem); `A = exp(πi/r)` and Lickorish's form, as in the second source: `μω_r` with all colours `e_0, …, e_(r-2)` and `μ = η'_r/2` replaces `η'_r ω'_r` with the even colours, which has the same brackets at this `A`. -/
def IsSO3Value (r : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (oM : Manifold.Orientation I M) (z : ℂ) : Prop :=
  Odd r ∧ 3 ≤ r ∧ ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ),
    IsSurgeryDiagram D o f M oM ∧ z = IsSO3Value.diagramValue r D o f

end WRT
