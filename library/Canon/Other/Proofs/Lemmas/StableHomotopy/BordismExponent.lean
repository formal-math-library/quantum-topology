import Canon.Other.Proofs.Lemmas.Algebra.FGUpToExponent
import Canon.Other.Proofs.Lemmas.StableHomotopy.PositiveStageConnectivity
import Canon.Other.Proofs.Lemmas.StableHomotopy.StageReduction

/-!
# The stable homotopy of `MTH` up to an exponent

In degree `n` the spectrum `MTH` receives all classes from the spectrum of `n + 2` coordinates, and
this from the Thom space of one stage of Milnor's join of its group. So `π_n MTH` is finitely
generated up to an exponent as soon as the stable homotopy of these Thom spaces is.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

namespace StableSymmetryType

variable (P : StableSymmetryType)

/-- `π_n MTH` is finitely generated up to an exponent if the stable homotopy of the Thom spaces of
the stages for `n + 2` coordinates is and their bottoms reach the low degrees. -/
theorem fgUpToExponent_stableBordismSpectrum_of_stages (n : ℕ)
    (hbottom : ∀ (L : ℕ) (K : ℤ),
      K ≤ ((L + 1) * Fintype.card (Finset.range (n + 2)) : ℕ) + (L : ℤ) →
      ∃ (Z : TopCat.{0}) (z₀ : Z)
        (j : C(Z, (P.plainDatum (Finset.range (n + 2))).StageThom (L + 1)))
        (hj : j z₀ = (P.plainDatum (Finset.range (n + 2))).stageBase (L + 1)),
        (∀ z, j z ∈ (P.plainDatum (Finset.range (n + 2))).stageBottom L) ∧
          Function.Surjective (Spectrum.stableHomotopyMap (suspensionMap j hj) K))
    (hfg : ∀ K : ℤ, FGUpToExponent ((suspensionSpectrum
      ((P.plainDatum (Finset.range (n + 2))).StageThom n)
      ((P.plainDatum (Finset.range (n + 2))).stageBase n)).StableHomotopyGroup K)) :
    FGUpToExponent (P.stableBordismSpectrum.StableHomotopyGroup n) := by
  let D := P.plainDatum (Finset.range (n + 2))
  let c : ℤ := (n * Fintype.card (Finset.range (n + 2)) : ℕ)
  have key : ∀ k : ℤ, k = (n : ℤ) + c - c →
      FGUpToExponent (D.madsenTillmann.StableHomotopyGroup k) := by
    rintro k rfl
    exact (hfg _).of_surjective (D.stageHom n _)
      (D.surjective_stageHom hbottom (L := n) (by omega))
  exact (key n (by ring)).of_surjective
    (AddMonoidHom.mk' (Spectrum.stableHomotopyMap (P.toStable (Finset.range (n + 2))) n)
      (Spectrum.stableHomotopyMap_add _))
    (P.surjective_toStable_range (fun h => absurd h (by omega)) (by omega))

end StableSymmetryType

end StableHomotopy

end Canon

end
