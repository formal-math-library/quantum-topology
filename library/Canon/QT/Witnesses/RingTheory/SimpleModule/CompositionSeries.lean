import Canon.RingTheory.SimpleModule.CompositionSeries
import Canon.RingTheory.SimpleModule.CompositionSeries.Sanity
import Mathlib.Data.ZMod.Defs

namespace QT.Witnesses.RingTheory.SimpleModule.CompositionSeries

/-- The ideal `2ℤ/4` of `ℤ/4`, as a submodule of `ℤ/4` over itself. -/
abbrev twoIdeal : Submodule (ZMod 4) (ZMod 4) := Submodule.span (ZMod 4) {2}

/-- The filtration `0 ≤ 2ℤ/4 ≤ ℤ/4` of `ℤ/4` over itself (its radical, and composition, series). -/
def filt4 : Module.Filtration (ZMod 4) (ZMod 4) where
  toRelSeries := ⟨2, ![⊥, twoIdeal, ⊤], fun i => by
    fin_cases i
    · exact (bot_le : (⊥ : Submodule (ZMod 4) (ZMod 4)) ≤ twoIdeal)
    · exact (le_top : twoIdeal ≤ ⊤)⟩
  head_eq_bot := rfl
  last_eq_top := rfl

/-- The filtration `0 ≤ 2ℤ/4 ≤ ℤ/4` has length `2` and its middle step is proper and nonzero. -/
theorem filt4_nondegenerate :
    filt4.toRelSeries.length = 2 ∧ filt4.toRelSeries 1 ≠ ⊥ ∧
      filt4.toRelSeries 1 ≠ ⊤ := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · have h2 : (2 : ZMod 4) ∈ twoIdeal := Submodule.mem_span_singleton_self 2
    change twoIdeal = ⊥ at h
    rw [h, Submodule.mem_bot] at h2
    exact absurd h2 (by decide)
  · have h1 : (1 : ZMod 4) ∈ twoIdeal := by
      change twoIdeal = ⊤ at h
      rw [h]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
    revert c
    decide

end QT.Witnesses.RingTheory.SimpleModule.CompositionSeries
