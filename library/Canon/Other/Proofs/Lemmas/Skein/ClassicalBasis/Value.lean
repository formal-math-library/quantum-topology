import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Basic
import Canon.Other.Proofs.Skein.Marked.ClassicalAlgebra

/-!
# The state sum of a diagram

The value of a diagram is the sum of the values of its states: a crossing is resolved in both ways
until none is left, and a diagram without crossings has its value as such.
-/

noncomputable section

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

open Classical in
/-- The state sum with a bound on the number of resolutions. -/
def valueAux : ℕ → CurveDiagram S → ClassModule S
  | 0, D => D.crossinglessValue
  | n + 1, D =>
    if h : ∃ φ DA DB, IsResolution φ D DA DB ∧ φ 0 ∈ D.crossingPoints then
      valueAux n h.choose_spec.choose + valueAux n h.choose_spec.choose_spec.choose
    else D.crossinglessValue

/-- The state sum of a diagram. -/
def value (D : CurveDiagram S) : ClassModule S :=
  D.valueAux D.crossingPoints.ncard

lemma value_of_isCrossingless {D : CurveDiagram S} (h : D.IsCrossingless) :
    D.value = D.crossinglessValue := by
  rw [value, crossingPoints_eq_empty_iff.2 h, Set.ncard_empty, valueAux]

end CurveDiagram

end Canon.MarkedSurface

end
