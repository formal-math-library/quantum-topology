import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.RankOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Tilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.RankTwoSimple
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TrivialColourValue

/-!
# `SU(2)_k` is a category at the level `k + 2`

## Main results

* `Canon.Sl2Level.isLevelCategory`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.Sl2Level

open LusztigSpecialisation
open CartanDatum (typeA)

/-- The weight zero is in the alcove of `sl₂` at `k + 2`. -/
theorem zero_mem_fundamentalAlcove (k : ℕ) :
    (0 : Fin 1 → ℤ) ∈ (typeA 1).fundamentalAlcove (k + 2) :=
  CartanDatum.mem_fundamentalAlcove_typeA_one.2 ⟨le_rfl, by simp⟩

/-- The tilting modules carry the structures asked of a category at the level `k + 2`. -/
theorem tilting_isLevelStructure (k : ℕ) :
    (∀ word : List (Fin 1), (typeA 1).IsLongestWord word → ∀ X Y : Tilting k,
      IsRMatrixCommutor (typeA 1) (param k) ((typeA 1).levelRoot (k + 2)) word X.obj Y.obj
        (BraidedCategory.braiding X Y).hom.hom.hom.hom.hom) ∧
    ∀ word : List (Fin 1), (typeA 1).IsLongestWord word → ∀ X : Tilting k,
      IsInverseRibbonAction (typeA 1) (param k) ((typeA 1).levelRoot (k + 2)) word X.obj
        (RibbonCategory.twist X).hom.hom.hom.hom.hom := by
  refine ⟨fun w hw X Y => ?_, fun w hw X => ?_⟩
  · obtain rfl := longestWord_typeA_one hw
    exact isRMatrixCommutor_rankOneBraiding (levelRoot_sq k) X Y
  · obtain rfl := longestWord_typeA_one hw
    exact isInverseRibbonAction_rMatrixRibbonOf (levelRoot_sq k)
      (isRankOneBraiding_rankOneBraided (levelRoot_sq k)) X

/-- `SU(2)_k` is the category of `sl₂` at the level `k + 2` with all weights. -/
theorem isLevelCategory (k : ℕ) :
    IsLevelCategory (typeA 1) (k + 2) Set.univ (Sl2Level k) := by
  refine ⟨CartanDatum.isSimple_fin_one _, ⟨0, rfl⟩, zero_mem_fundamentalAlcove k, fun _ _ _ _ =>
      trivial,
    inferInstance, inferInstance, inferInstance, inferInstance, (tilting_isLevelStructure k).1,
    (tilting_isLevelStructure k).2, 𝟭 _, inferInstance, ⟨fun X Y => ?_, fun _ => rfl⟩,
    inferInstance, inferInstance, inferInstance, inferInstance,
    fun Y => ⟨fun _ => ⟨Y.as, fun _ _ => trivial, ⟨Iso.refl _⟩⟩, fun _ => ⟨Y, ⟨Iso.refl _⟩⟩⟩⟩
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Canon.Sl2Level

end
