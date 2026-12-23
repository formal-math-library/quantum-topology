import Canon.Skein.PoissonOrder.Basic
import Mathlib.Data.ZMod.Basic


noncomputable section

namespace PoissonOrderBasicWidening.SymplecticCore

def zero4 : PoissonAlgebra (ZMod 4) (ZMod 4) where
  bracket := 0
  bracket_self _ := by simp
  jacobi _ _ _ := by simp
  leibniz _ _ _ := by simp

theorem poissonCore_zero4 (I : Ideal (ZMod 4)) : zero4.poissonCore I = I := by
  have hP : ∀ J : Ideal (ZMod 4), zero4.IsPoissonIdeal J := fun J a _ b => by
    simp [zero4]
  exact le_antisymm (sSup_le fun _ hJ => hJ.2) (le_sSup ⟨hP I, le_rfl⟩)

theorem symplecticCore_zero4 (m : MaximalSpectrum (ZMod 4)) : zero4.symplecticCore m = {m} := by
  ext m'
  change zero4.poissonCore m'.asIdeal = zero4.poissonCore m.asIdeal ↔ m' ∈ ({m} : Set _)
  rw [Set.mem_singleton_iff, poissonCore_zero4, poissonCore_zero4]
  exact ⟨MaximalSpectrum.ext, fun h => h ▸ rfl⟩

theorem not_isReduced_zmod_four : ¬ IsReduced (ZMod 4) := by
  intro h
  exact absurd (h.eq_zero (2 : ZMod 4) ⟨2, by decide⟩) (by decide)

end PoissonOrderBasicWidening.SymplecticCore
