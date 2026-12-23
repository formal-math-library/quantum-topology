import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Reduction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SlideExistence
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.Manifold.Surgery.Presentation
import Canon.Other.Proofs.QuantumInvariant.HabiroRing
import Canon.Other.Proofs.QuantumInvariant.UnifiedWRT
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Lawrence's integrality conjecture: proof
-/

noncomputable section

namespace Canon.QuantumInvariant

/-- Integrality at every root of unity: the WRT invariant of an integral homology sphere at `ζ`
lies in `ℤ[ζ]`.

Route: Corollary 1.3 follows from Theorem 1.2, thus from Theorems 10.2 and 11.1. The manifold is
surgery on some framed link (`lickorish_wallace_proved`); in place of an admissible surgery link,
handle slides (`SpatialFramedLink.exists_slide`), blow-ups and reversals give an algebraically
split link framed `±1` with the same values (`SpatialFramedLink.exists_split_isWRTValue_iff`).
Theorem 8.2 is `BraidWord.exists_cyclotomicExpansion` for the braid closure of that link, which
gives it an element of the Habiro ring with those values
(`SpatialFramedLink.exists_habiroRing_isWRTValue_iff_of_diagonal`), hence values in `ℤ[ζ]`
(`SpatialFramedLink.mem_adjoin_of_isWRTValue_of_diagonal`). Departures: slides are built in a
plumbing and compared in the skein algebra of the punctured torus; neither Kirby's theorem nor
invariance under Hoste moves is used, as every presentation is treated. -/
theorem wrtInvariant_mem_adjoin_proved (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) (r : ℕ) (hr : 0 < r) (ζ₄ : ℂˣ)
    (h : IsPrimitiveRoot (ζ₄ : ℂ) (4 * r)) :
    (∃ x : ℂ, M.IsWRTInvariant r ζ₄ x) ∧
      ∀ x : ℂ, M.IsWRTInvariant r ζ₄ x → x ∈ Algebra.adjoin ℤ ({(ζ₄ : ℂ) ^ 4} : Set ℂ) := by
  have := hM.connectedSpace
  obtain ⟨L, N, hN, hMN⟩ := lickorish_wallace_proved M
  exact M.wrtInvariant_mem_adjoin_of_slide
    (fun L _ _ hij => L.exists_slide hij) hM ⟨L, N, hN, hMN.symm⟩ r hr ζ₄ h

end Canon.QuantumInvariant

end
