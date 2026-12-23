import Canon.Skein.PoissonOrder.Basic
import Mathlib.Data.ZMod.Basic


noncomputable section

namespace PoissonOrderBasicWidening.SymplecticCoresPartition

def zero4 : PoissonAlgebra (ZMod 4) (ZMod 4) where
  bracket := 0
  bracket_self _ := by simp
  jacobi _ _ _ := by simp
  leibniz _ _ _ := by simp

theorem symplecticCoresPartition_zero4 :
    zero4.symplecticCoresPartition = Set.range fun m : MaximalSpectrum (ZMod 4) => {m} := by
  have hP : ∀ J : Ideal (ZMod 4), zero4.IsPoissonIdeal J := fun J a _ b => by
    simp [zero4]
  have hcore : ∀ I : Ideal (ZMod 4), zero4.poissonCore I = I := fun I =>
    le_antisymm (sSup_le fun _ hJ => hJ.2) (le_sSup ⟨hP I, le_rfl⟩)
  have hC : ∀ m : MaximalSpectrum (ZMod 4), zero4.symplecticCore m = {m} := by
    intro m
    ext m'
    change zero4.poissonCore m'.asIdeal = zero4.poissonCore m.asIdeal ↔ m' ∈ ({m} : Set _)
    rw [Set.mem_singleton_iff, hcore, hcore]
    exact ⟨MaximalSpectrum.ext, fun h => h ▸ rfl⟩
  change Set.range zero4.symplecticCore = _
  exact congrArg Set.range (funext hC)

theorem not_isReduced_zmod_four : ¬ IsReduced (ZMod 4) := by
  intro h
  exact absurd (h.eq_zero (2 : ZMod 4) ⟨2, by decide⟩) (by decide)

end PoissonOrderBasicWidening.SymplecticCoresPartition
