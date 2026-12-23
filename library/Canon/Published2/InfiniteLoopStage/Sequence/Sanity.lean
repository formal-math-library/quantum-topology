/-
Tests for the sequence of the loop spaces of a spectrum.
-/
import Canon.Published2.InfiniteLoopStage.Sanity
import Canon.Published2.InfiniteLoopStage.Sequence

/-!
# Tests for the sequence of the loop spaces of a spectrum

Its maps are the composite structure maps, its colimit is the infinite loop space, and for the
shifted spectrum its spaces are the loop spaces of the next levels.  For the spectrum of real lines
the maps out of the first space are injective.
-/

namespace Published2.InfiniteLoopStage.SequenceSanity

open CategoryTheory Limits CobordismProgram

variable (E : SequentialSpectrum.{0})

/-- The spaces are the loop spaces `Ω^n E_n`. -/
theorem sequence_obj (n : ℕ) :
    (sequence E).obj n = TopCat.toSSet.obj (TopCat.of (GenLoop (Fin n) (E.space n) (E.base n))) :=
  rfl

/-- The maps are the composite structure maps. -/
theorem sequence_map {p n : ℕ} (h : p ≤ n) :
    (sequence E).map (homOfLE h) = TopCat.toSSet.map (stageMap E h) :=
  map_ofSequence_map TopCat.toSSet (loopStageSucc E) p n h

/-- The colimit is the infinite loop space, with the canonical maps. -/
theorem colimit_sequence (n : ℕ) :
    infiniteLoop.obj E = colimit (sequence E) ∧ toInfiniteLoop E n = colimit.ι (sequence E) n :=
  ⟨rfl, rfl⟩

/-- The spaces of the sequence of `Σ^k E` are the spaces `Ω^n E_{k + n}`. -/
theorem sequence_spectrumShift (k n : ℕ) :
    (sequence (spectrumShift E k)).obj n =
      TopCat.toSSet.obj (TopCat.of (GenLoop (Fin n) (E.space (k + n)) (E.base (k + n)))) :=
  rfl

/-- Example. For the spectrum of real lines the maps out of the first space are injective. -/
theorem injective_sequence_line_map (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Function.Injective (((sequence line).map (homOfLE n.zero_le)).app k) := fun x y h =>
  Sanity.injective_toInfiniteLoop_line k (by
    rw [← Sanity.map_stageMap_comp_toInfiniteLoop line n.zero_le, ← sequence_map]
    exact congrArg ((toInfiniteLoop line n).app k) h)

end Published2.InfiniteLoopStage.SequenceSanity
