import Canon.Other.Proofs.Lemmas.StableHomotopy.BordismExponent
import Canon.Other.Proofs.Lemmas.StableHomotopy.JoinStages
import Canon.Other.Proofs.Lemmas.StableHomotopy.StemExponent

/-!
# The homotopy of `MTH` is finitely generated up to an exponent

The stems of positive degree are killed by exponents, so the stable homotopy of the Thom spaces
over the stages of the join is finitely generated up to an exponent, and with it that of `MTH`.

## Main statements

* `Canon.StableHomotopy.StableSymmetryType.fgUpToExponent_stableBordismSpectrum`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

/-- `π_n MTH` is finitely generated up to an exponent. -/
theorem StableSymmetryType.fgUpToExponent_stableBordismSpectrum (P : StableSymmetryType) (n : ℕ) :
    FGUpToExponent (P.stableBordismSpectrum.StableHomotopyGroup n) := by
  let D := P.plainDatum (Finset.range (n + 2))
  obtain ⟨N, φ, hφ, hi⟩ := (P.isCompactLie _).exists_faithful
  exact P.fgUpToExponent_stableBordismSpectrum_of_stages n
    (fun L K hK => D.exists_surjective_bottom L rfl K hK)
    fun K => D.fgUpToExponent_stageThom n rfl ⟨N, φ.comp (P.pullback _).subtype,
      hφ.comp continuous_subtype_val, hi.comp Subtype.val_injective⟩
      (fun _ hk => exists_nsmul_stem_eq_zero hk) K

end StableHomotopy

end Canon

end
