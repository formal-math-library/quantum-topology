import Canon.Lemmas.TopologicalTheories.Subfactor.SpokeModels.FourArms.FlatRotation
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FourArmsModel

/-!
# Existence of the 4442 subfactor

The evaluated flat field of the rotation of the long arms discharges the hypothesis of the 4442
model.

## Main statements

* `FarTopology.Subfactor.exists_fourArms`
-/

open Module Subfactor SmallIndexSubfactors

universe u

namespace FarTopology.Subfactor

/-- **The 4442 subfactor**: an irreducible inclusion of index `3 + √5`, not Temperley–Lieb–Jones,
with at most `14` dimensions in the box space `A 0 4`. -/
theorem exists_fourArms :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧
        IsIrreducible N M ∧ VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal (3 + √5) ∧
        ¬ IsTemperleyLiebJones N M ∧
        ∀ (𝔄 : Type) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
          (G : CommutingSquareLattice 𝔄), IsStandardInvariant N M G →
          finrank ℂ (G.alg 0 4) ≤ 14 :=
  exists_fourArms_of_field FourArms.exists_flat_rotation_left

end FarTopology.Subfactor
