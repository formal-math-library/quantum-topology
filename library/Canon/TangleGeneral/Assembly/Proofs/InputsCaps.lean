import Canon.TangleGeneral.Assembly.Proofs.StepValuesMarked
import Canon.TangleGeneral.Higher.Proofs.Cap.SlotReading

/-!
# The attachments of the caps in every dimension

From dimension two on the caps with zero marks, over the smooth frames of turns, are attached to
the marked tangles without critical points at the first step.

## Main definitions

* `TangleGeneral.Higher.capBottom k m`, `TangleGeneral.Higher.capTop k m`: the caps and their
  boundaries among the marked tangles.

## Main results

* `TangleGeneral.Higher.isAttached_capTop`: the attachments, in the form of the assembly.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Generation (cellWith cellBoundaryWith cellBoundaryWithι IsAttached attachingMap)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Higher

variable (k m : ℕ)

/-- The boundaries of the caps with zero marks. -/
abbrev capBottom : cellBoundaryWith (k + (m + 1)) (smoothFrameSet k (m + 1) : SSet.{0}) ⟶
    (markedPart k (m + 1) 0).toDiagram :=
  attachingMap (capMap (zeroMark k (m + 1)))
    fun z ↦ capMap_mem_zero_iff (zeroMark k (m + 1)) z

/-- The caps with zero marks. -/
abbrev capTop : cellWith (k + (m + 1)) (smoothFrameSet k (m + 1) : SSet.{0}) ⟶
    (markedPart k (m + 1) 1).toDiagram :=
  Sub.lift (capMap (zeroMark k (m + 1))) (markedPart k (m + 1) 1)
    fun z ↦ capMap_mem (zeroMark k (m + 1)) z

variable {k m}

/-- **The caps are attached in every dimension.** -/
theorem isAttached_capTop :
    IsAttached (cellBoundaryWithι (k + (m + 1)) (smoothFrameSet k (m + 1) : SSet.{0}))
      (capBottom k m) (capTop k m) (Sub.homOfLE (monotone_markedPart (Nat.zero_le 1))) :=
  isAttached_markedPart_cap (k := k) (n := m + 1) (zeroMark k (m + 1))

end TangleGeneral.Higher

end
