import Canon.Lemmas.SmallIndexSubfactors.Completeness.IndexFourFiveRuns.Three
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.SplitChildren
import Canon.Subfactor.SmallIndex.Proofs.IndexFourFive.Dead

/-!
# The search from 3 chain edges below index five closes

Each state of the table has all its children among the leaves and the later states, checked by
the kernel.

## Main results

* `SmallIndexSubfactors.closesWith_fourFiveStatesThree`: the table closes.
-/

namespace SmallIndexSubfactors

open Enumeration Vines

/-- The test on the entry `i` of the table from 3 chain edges. -/
noncomputable def fourFiveEntryThree (i : ℕ) : Bool :=
  let T := chainState 3 :: fourFiveStatesThree
  let s := T.getD i []
  let leaf := fun t : List LevelUnits =>
    stillChain 3 (t.map LevelUnits.leftRows) || fourFiveLeaf 3 3 t
  leaf s || (splitChildren 4 (normFilters 5 1) (searchFilters 5 1) s).all fun c =>
    leaf c || (T.drop (i + 1)).any fun t => sameSizes c t && sameUpTo c t

-- The kernel checks run one after another, so that their memory does not add up.
set_option maxHeartbeats 4000000 in
/-- Every entry of the table closes. -/
theorem fourFiveEntryThree_all :
    ∀ i ∈ List.range' 0 122, fourFiveEntryThree i = true := by
  rw [← List.all_eq_true, show List.range' 0 122 =
      ([(0, 8), (8, 8), (16, 3), (19, 3), (22, 2), (24, 8), (32, 8), (40, 8), (48, 8), (56, 8),
        (64, 8), (72, 8), (80, 4), (84, 4), (88, 4), (92, 4), (96, 8), (104, 8),
        (112, 10)] : List (ℕ × ℕ)).flatMap
          fun c => List.range' c.1 c.2 from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil,
    Bool.and_eq_true, and_true]
  and_intros <;> decide +kernel

/-- **The table from 3 chain edges closes.** -/
theorem closesWith_fourFiveStatesThree :
    closesWith 4 (searchFilters 5 1)
      (fun s => stillChain 3 (s.map LevelUnits.leftRows) || fourFiveLeaf 3 3 s)
      (chainState 3 :: fourFiveStatesThree) = true := by
  refine closesWith_of_forall fun i hi => ?_
  have hlen : (chainState 3 :: fourFiveStatesThree).length = 122 := by decide +kernel
  have h : fourFiveEntryThree i = true :=
    fourFiveEntryThree_all i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  exact entryCloses_of_sameSizes 4 (normFilters 5 1) _ (fun _ => rfl) _ _ _ h

end SmallIndexSubfactors
