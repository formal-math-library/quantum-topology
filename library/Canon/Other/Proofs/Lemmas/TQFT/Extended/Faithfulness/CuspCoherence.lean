import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Coherence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Evaluation

/-!
# Coherence of cusps in the oriented presentation

Pastings of coherence cells and cusps between powers of the presented circle are shuffles: the
form of coherence that evaluation on 2-morphisms uses.

## Main results

* `Bord2.Oriented.cuspCoherence`.
-/

namespace Canon.Bord2.Oriented

/-- Pastings of coherence cells and cusps between powers of the presented circle are shuffles. -/
theorem cuspCoherence : CuspCoherence :=
  fun θ h => exists_isShuffle_of_isPastingOf θ h

end Canon.Bord2.Oriented
