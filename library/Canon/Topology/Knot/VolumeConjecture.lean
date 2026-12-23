import Canon.Analysis.SpecialFunctions.Dilogarithm
import Canon.Geometry.Manifold.ChernSimons.Perturbative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Nullstellensatz


noncomputable section

open Complex
open scoped Real MatrixGroups

def aPolynomialCurve {Γ : Type*} [Group Γ] (γl γm : Γ) : Set (ℂˣ × ℂˣ) :=
  {p | ∃ P ∈ (MvPolynomial.vanishingIdeal ℂ
      {z | ∃ ρ : Γ →* SL(2, ℂ), ∃ q ∈ ChernSimons.peripheralEigenvalues γl γm ρ,
        z = ![(q.1 : ℂ), q.2]}).minimalPrimes,
    ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ P) = 1 ∧ P ≠ Ideal.span {MvPolynomial.X 0 - 1} ∧
      ![(p.1 : ℂ), p.2] ∈ MvPolynomial.zeroLocus ℂ P}

def knotAPolynomialCurve {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] (f : C(Y, X))
    (y : Y) (γl γm : FundamentalGroup Y y) : Set (ℂˣ × ℂˣ) :=
  aPolynomialCurve (FundamentalGroup.map f y γl) (FundamentalGroup.map f y γm)

def figureEightTheta (a : ℝ) : ℝ :=
  Real.arccos (Real.cos (2 * π * a) - 1 / 2)

def figureEightVolumeFunction (a : ℝ) : ℝ :=
  Real.lobachevsky (a * π + figureEightTheta a / 2) -
    Real.lobachevsky (a * π - figureEightTheta a / 2)

namespace ColoredJones

/-- A labelling of the arcs into which the crossings cut the closure of the braid word `w` on `n`
strands: `z t p` is the label of strand `p` at level `t`, above crossing `t` and below crossing
`t - 1`. A label stands for the power `ξ ^ i` of `ξ = exp (2πi/N)` on an arc that carries the basis
vector `e_i`. So no label is zero, and at a crossing with `i`, `j` above and `k`, `l` below the two
upper labels have the same product as the two lower ones, the entry of the `R`-matrix being zero
unless `i + j = k + l`. A strand that does not meet the crossing keeps its label, and the closure
joins the last level to the first. -/
def IsClosedBraidLabeling {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (z : Fin (w.length + 1) → Fin n → ℂ) : Prop :=
  (∀ t p, z t p ≠ 0) ∧
  (∀ t : Fin w.length,
    let a : Fin n := ⟨(w.get t).1, by omega⟩
    let b : Fin n := ⟨(w.get t).1 + 1, by omega⟩
    z t.castSucc a * z t.castSucc b = z t.succ a * z t.succ b ∧
      ∀ p, p ≠ a → p ≠ b → z t.succ p = z t.castSucc p) ∧ z (Fin.last _) = z 0

/-- The potential function `V` of the diagram of the closure of the braid word `w`, as a function
of the labels of the arcs: the sum over the crossings of the five dilogarithms that approximate
the entry of the `R`-matrix there at `exp (2πi/N)`. A label `z t p` sits at level `t` on strand
`p`; the summation index of a crossing is the ratio of the two labels joined by it, which is the
same for both pairs.

Convention: `V` is the dilogarithm sum alone; the logarithmic terms left unspecified by the source are omitted.
-/
def potentialFunction {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (z : {z : Fin (w.length + 1) → Fin n → ℂ // IsClosedBraidLabeling w z}) : ℂ :=
  ∑ t : Fin w.length,
    let a : Fin n := ⟨(w.get t).1, by omega⟩
    let b : Fin n := ⟨(w.get t).1 + 1, by omega⟩
    if (w.get t).2 then
      dilog (z.1 t.castSucc b / z.1 t.succ a) + dilog (z.1 t.succ a) + dilog (z.1 t.castSucc a) +
        dilog ((z.1 t.succ b)⁻¹) + dilog ((z.1 t.castSucc b)⁻¹)
    else
      dilog (z.1 t.succ a / z.1 t.castSucc b) + dilog ((z.1 t.succ a)⁻¹) +
        dilog ((z.1 t.castSucc a)⁻¹) + dilog (z.1 t.succ b) + dilog (z.1 t.castSucc b)

end ColoredJones
