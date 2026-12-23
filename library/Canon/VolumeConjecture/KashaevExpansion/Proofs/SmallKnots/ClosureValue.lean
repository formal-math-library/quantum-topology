/-
Kashaev values of the knots that a braid word presents with either direction.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Assembly
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.StateSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.ClosureKnot

/-!
# The values of a knot with the code of a closed braid

A sum may be computed from another braid word than the one of the certificates: when the codes of
the two words are joined by a checked chain, they present the same knots up to the direction,
which the values do not see.

## Main results

* `VolumeConjecture.Expansion.kashaevValue_of_isClosureKnot`: the values are the state sum.
-/

noncomputable section

open scoped Manifold
open Metric

namespace VolumeConjecture.Expansion

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The values of a knot presented by a word, with either direction, are its state sum.** -/
theorem kashaevValue_of_isClosureKnot {n : ℕ} {w : List (Fin (n + 1 - 1) × Bool)}
    (hK : IsClosureKnot ⟨n + 1, w⟩ K) {N : ℕ} (hN : 1 ≤ N) :
    kashaevValue K N = stateSum N w := by
  obtain ⟨L₀, hc, hiso | hiso⟩ := hK
  · exact eval₂_ofLink_eq_stateSum hc hiso (by omega)
  · rw [← Knot.Link.toSphere_reverse] at hiso
    rw [kashaevValue_of_isotopicB hiso, kashaevValue_reverse L₀ hN]
    exact eval₂_ofLink_eq_stateSum hc (Knot.Link.IsotopicB.refl _) (by omega)

end VolumeConjecture.Expansion

end
