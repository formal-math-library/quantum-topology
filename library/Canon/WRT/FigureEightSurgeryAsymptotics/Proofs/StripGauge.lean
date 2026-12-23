import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Hyperbolic.ChernSimons
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.SurgeryPath

/-!
# Deformed gauges of the figure-eight knot complement

For a parameter `v` of the strip a deformed gauge is a map `g : H³ → SL(2, ℂ)` that the
figure-eight group moves by the holonomy of the shapes of `v`, up to sign, and that is upper
triangular high above the cusp at infinity with a logarithm of its corner changing by given
periods `U`, `W` along the meridian `1` and the longitude `-2√3 i`.  For `v = 0` it is a gauge
of the complete structure; at a filling `p U + W = 0` it is the pull back of a gauge of the
filled manifold.

## Main definitions

* `WRT.FigureEightAsymptotics.complementGroup`, `WRT.FigureEightAsymptotics.stripHolonomy`
* `WRT.FigureEightAsymptotics.meridianPeriod`, `WRT.FigureEightAsymptotics.longitudePeriod`
* `WRT.FigureEightAsymptotics.IsStripGauge`
* `WRT.FigureEightAsymptotics.periodGroup`: the numbers of real part in `π² ℤ`.
-/

noncomputable section

open Complex
open scoped Real ContDiff MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic
open Canon.UpperHalfSpace3.FigureEight (figureEightGroup Parameters)

/-- The figure-eight group as a group of isometries of the first model. -/
def complementGroup : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  figureEightGroup.comap isometryGroupEquiv.toMonoidHom

/-- The holonomy of the shapes of a parameter in the first model. -/
def stripHolonomy (v : ℂ) : complementGroup →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  (isometryGroupEquiv.symm.toMonoidHom.comp (Parameters.ofStrip v).holonomy).comp
    (MonoidHom.subgroupComap isometryGroupEquiv.toMonoidHom figureEightGroup)

/-- Half the logarithm of the holonomy of the meridian, on the branch `a`. -/
def meridianPeriod (a : ℤ) (v : ℂ) : ℂ :=
  Canon.UpperHalfSpace3.FigureEight.Surgery.meridian v / 2 + a * π * I

/-- Half the logarithm of the holonomy of the longitude, on the branch `b`. -/
def longitudePeriod (b : ℤ) (v : ℂ) : ℂ :=
  π * I - v + b * π * I

/-- A deformed gauge at the parameter `v` with the periods `U` and `W`. -/
def IsStripGauge (v U W : ℂ) (g : UpperHalfSpace → SL(2, ℂ)) : Prop :=
  ContDiffOn ℝ ∞ (gaugeEntries g) {y | 0 < y.2} ∧
    (∀ (x : complementGroup) (q : UpperHalfSpace),
      moebius (g (x • q)) = stripHolonomy v x * moebius (g q)) ∧
    ∃ (T : ℝ) (l : ℂ × ℝ → ℂ), 0 < T ∧ ContDiffOn ℝ ∞ l {y | T < y.2} ∧
      (∀ q : UpperHalfSpace, T < q.t →
        (g q : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
          (g q : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = exp (l (q.z, q.t))) ∧
      ∀ y : ℂ × ℝ, T < y.2 →
        l (y.1 + 1, y.2) = l y + U ∧ l (y.1 - 2 * Real.sqrt 3 * I, y.2) = l y + W

/-- The numbers with real part a multiple of `π²`: integrals agree up to these. -/
def periodGroup : AddSubgroup ℂ :=
  (AddSubgroup.zmultiples (π ^ 2)).comap reAddGroupHom

/-- A number is a period if its real part is a multiple of `π²`. -/
theorem mem_periodGroup {z : ℂ} : z ∈ periodGroup ↔ ∃ k : ℤ, z.re = k * π ^ 2 := by
  simp [periodGroup, AddSubgroup.mem_zmultiples_iff, eq_comm]

end WRT.FigureEightAsymptotics
