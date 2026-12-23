/-
The corrected series of a link.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.Published2.JacobiDiagram.ConnSumSeries
import Canon.Published2.LinkIntegral.Series
import Canon.RingTheory.GradedCompletionExp
import Mathlib.Algebra.CharP.Invertible

/-!
# The series of configuration space integrals corrected by the anomaly

The series of configuration space integrals of a link changes under isotopies with the Gauss
integrals of the components.  On every component the exponential of a multiple of the anomaly of
Bott and Taubes undoes this change.

## Main definitions

* `Published2.LinkIntegral.gaussIntegral`: the Gauss integral of a closed curve.
* `Published2.LinkIntegral.correctedSeries`: the series corrected by the anomaly.
-/

open Jacobi Published2.JacobiDiagram

noncomputable section

namespace Published2.LinkIntegral

variable {S : Type} [Fintype S]

/-- The **Gauss integral** `I(θ)` of a closed curve `c` of period `2π` in `ℝ³`: the configuration
space integral, for the form of Gauss, of the diagram `θ` with one chord on the curve.

See more: poirier-configuration-space-integral p.4
See more: ohtsuki-problems-invariants p.58
Convention: the chord is directed from the first of its ends. -/
def gaussIntegral (c : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  integral gaussForm (Diagram.singleChord.toTangleDiagram fun v => v.elim0) {Sum.inr (0 : Fin 2)}
    fun _ => c

/-- The **series of configuration space integrals corrected by the anomaly**, of a link `γ` in
`ℝ³`: the series `Z(γ)` of the link, multiplied by `exp (-(I(θ_i) / 2) α)` on every component `i`,
where `I(θ_i)` is the Gauss integral of the component and `α` is the anomaly of Bott and Taubes.
This product does not change under isotopies of the link.

See more: poirier-configuration-space-integral p.5
See more: ohtsuki-problems-invariants p.59
Convention: `α` is Ohtsuki's anomaly, twice the one of Poirier; coefficients are in a field that is a real algebra. -/
def correctedSeries [LinearOrder S] (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]
    (γ : S → ℝ → EuclideanSpace ℝ (Fin 3)) :
    GradedCompletion.space (TangleSpace.degreePart k fun _ : S => SiteKind.circle) :=
  connSumAll k (fun _ => Or.inr rfl) (fun i => GradedCompletion.exp <|
    algebraMap ℝ k (-gaussIntegral (γ i) / 2) • bottTaubesAnomaly k) (series k γ)

end Published2.LinkIntegral
