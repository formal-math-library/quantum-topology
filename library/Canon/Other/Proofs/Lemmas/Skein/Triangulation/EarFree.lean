import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Main
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.NoEar

/-!
# Triangulations without ears of punctured bordered surfaces

A connected surface with marked points on each boundary circle and nowhere else has an ideal
triangulation in which no face has two boundary sides, unless it is a closed disc.

## Main results

* `Canon.MarkedSurface.IsPuncturedBordered.exists_hasNoEar_or_disc`
-/

noncomputable section

open Metric
open scoped Manifold

namespace Canon.MarkedSurface.IsPuncturedBordered

variable {S : MarkedSurface}

/-- **Triangulations without ears exist unless the surface is a disc.** -/
theorem exists_hasNoEar_or_disc [ConnectedSpace S.carrier] (hS : S.IsPuncturedBordered)
    (hb : S.BoundaryMarked) :
    (∃ T : IdealTriangulation S, T.gluing.HasNoEar) ∨
      Nonempty (S.carrier ≃ₜ closedBall (0 : ℂ) 1) := by
  rcases hS.nonempty_idealTriangulation_or_exceptional with ⟨⟨T⟩⟩ | he | ⟨hd, -, -⟩
  · exact T.exists_hasNoEar_or_disc hb
  · obtain ⟨p, hp⟩ := hS.1
    exact absurd (hb hp) (he ▸ Set.notMem_empty p)
  · exact .inr hd

end Canon.MarkedSurface.IsPuncturedBordered

end
