/-
The fusion rules, F-symbols and R-symbols of the anyon models SU(2)_k.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Unitary
import Canon.TuraevViro.Admissible
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The anyon models `SU(2)_k`

The particles of `SU(2)_k` have the spins `0, 1/2, …, k/2`.  They are labelled here by twice their
spin, a number `a ≤ k`.

## Main definitions

* `Published2.AnyonModel.su2N k a b c`: the fusion rules.
* `Published2.AnyonModel.su2Dim k a`: the quantum dimension `[a + 1]`.
* `Published2.AnyonModel.su2F k a b c u e f`: the F-symbols.
* `Published2.AnyonModel.su2R k a b c`: the R-symbols.
-/

noncomputable section

namespace Published2.AnyonModel

open Complex Real QuantumGroup TuraevViro

variable (k : ℕ) (a b c u e f : Fin (k + 1))

/-- The fusion rules of `SU(2)_k`: the particle `c` occurs in `a × b`, and then once. For the spins
`j₁`, `j₂` and `j` this means that `j` is one of the numbers
`|j₁ - j₂|, |j₁ - j₂| + 1, …, min (j₁ + j₂) (k - j₁ - j₂)`, that is, that the colours `a`, `b`, `c`
are an admissible triple at the level `k + 2`.

See more: bfn-measurement-only-interferometry p.51
Convention: a particle is labelled by twice its spin. -/
def su2N : Prop :=
  Admissible (k + 2) a b c

instance : Decidable (su2N k a b c) :=
  inferInstanceAs (Decidable (Admissible _ _ _ _))

/-- The quantum dimension `d_a = [a + 1] = sin ((a + 1)π / (k + 2)) / sin (π / (k + 2))` of the
particle `a` of `SU(2)_k`.

See more: bfn-measurement-only-interferometry p.51
Convention: a particle is labelled by twice its spin. -/
def su2Dim : ℝ :=
  Real.sin ((a + 1) * π / (k + 2)) / Real.sin (π / (k + 2))

/-- The F-symbol `[F^{abc}_u]_{ef}` of `SU(2)_k`: the coefficient of the tree `a (b c)` with inner
label `f` in the tree `(a b) c` with inner label `e`, both of total charge `u`. With the spins
`j₁ = a / 2`, … it is `(-1)^{j₁ + j₂ + j₃ + j}` times the square root of the product of the quantum
dimensions of `e` and `f` times the quantum `6j`-symbol `{j₁ j₂ j₁₂; j₃ j j₂₃}`.

See more: bfn-measurement-only-interferometry p.51
Convention: a particle is labelled by twice its spin; the value is 0 when a vertex of one of the two trees is not allowed by the fusion rules. -/
def su2F : ℂ :=
  if su2N k a b e ∧ su2N k e c u ∧ su2N k b c f ∧ su2N k a f u then
    ((-1) ^ ((a + b + c + u : ℕ) / 2) * √(su2Dim k e * su2Dim k f) *
      unitarySixJ (k + 2) ![(a : ℕ) / 2, (b : ℕ) / 2, (e : ℕ) / 2, (c : ℕ) / 2, (u : ℕ) / 2,
        (f : ℕ) / 2] : ℝ)
  else 0

/-- The R-symbol `R^{ab}_c` of `SU(2)_k`, the phase by which the counterclockwise exchange of `a`
and `b` acts when their total charge is `c`. With the spins `j₁ = a / 2`, `j₂ = b / 2`, `j = c / 2`
and `q = e^{2πi/(k + 2)}` it is `(-1)^{j - j₁ - j₂} q^{(j(j + 1) - j₁(j₁ + 1) - j₂(j₂ + 1)) / 2}`.

See more: bfn-measurement-only-interferometry p.51
Convention: a particle is labelled by twice its spin, so that `j(j + 1) = c(c + 2)/4`; the value is 0 when `c` does not occur in `a × b`. -/
def su2R : ℂ :=
  if su2N k a b c then
    (-1) ^ ((a + b - c : ℕ) / 2) *
      cexp (π * I / (k + 2) * ((c * (c + 2) - a * (a + 2) - b * (b + 2) : ℤ) / 4))
  else 0

end Published2.AnyonModel

end
