/-
The skein and the vacua modular functors at level K, from the facts about each of them.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.AlcoveBoxData
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.Assembly
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BlockFramesExist
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.LoopFrames
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.VacuaInputs
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Swap
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.VacuaHalfTurn
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.SkeinInputs.BoxInputs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.UnionSwap

/-!
# The comparison at level `K`

With the graph of alcove diagrams and the box, the inputs of a skein and of a vacua
modular functor at level `K` give box data, and with the loop frames an isomorphism with
a rescaled vacua functor.

## Main results

* `FarTopology.ConformalBlocks.SkeinVacua.exists_isomorphism_of_separatesLabels`: the comparison.
-/

noncomputable section

open CategoryTheory BordismB BordismB.MarkedSurface CFT KazhdanWenzl
open scoped Manifold ContDiff

namespace FarTopology.ConformalBlocks.SkeinVacua

variable {N K : ℕ} {hN : 2 ≤ N}

/-- **The comparison at level `K`**: when loops separate its labels, a skein
functor is isomorphic to a rescaling of any vacua functor. -/
theorem exists_isomorphism_of_separatesLabels (hK : 1 ≤ K)
    {V W : BordismB.ModularFunctor (LevelLabel hN K)}
    (hV : IsSkeinModularFunctor hN K V) (hW : IsVacuaModularFunctor W)
    (hsep : SeparatesLabels V) :
    ∃ a : LevelLabel hN K → ℂˣ,
      Nonempty (BordismB.ModularFunctor.Isomorphism V (rescale a W)) := by
  obtain ⟨β, hβ, hβ'⟩ : ∃ β : LevelLabel hN K,
      β.weight.1 = boxShift N ⟨0, by omega⟩ ∧ β ≠ ModularFunctor.LabelSet.one :=
    AlcoveBox.exists_box hN hK
  obtain ⟨D⟩ := AlcoveBox.nonempty_boxData hK β hβ (SkeinInputs.hasBoxInputs hK hV β hβ)
    (VacuaInputs.hasBoxInputs hW hK β hβ (IsVacuaModularFunctor.quadratic_halfTurn hW β hβ))
    hasBlockFrames
  exact exists_isomorphism_of_boxData (Skein.hasSymmetricUnion_level hV) hW.hasSymmetricUnion hsep
    hβ' D @nonempty_loopFrame

end FarTopology.ConformalBlocks.SkeinVacua

end
