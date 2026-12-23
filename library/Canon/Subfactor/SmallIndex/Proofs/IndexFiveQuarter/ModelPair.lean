/-
The two models of index sin² (3π/7) / sin² (π/7).
-/
import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.Invariance
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.SpinOneModel
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.SuThreeModel

/-!
# The two models below index `3 + √5`

The spin-one subfactor of `su(2)₅` and the `su(3)₄` subfactor have one index, about `5.049`, below
`3 + √5`, and their boxes `A 0 2` have dimensions three and two.

## Main results

* `FarTopology.Subfactor.exists_pairModels`
-/

open VonNeumannAlgebra (jonesIndex)
open SmallIndexSubfactors
open Module

namespace FarTopology.Subfactor

open _root_.Subfactor

universe u

/-- The index of the two models is below `3 + √5`. -/
theorem spinOneIndex_lt : (SpinOne.root ^ 2 - 1) ^ 2 < 3 + √5 := by
  obtain ⟨hl, hu⟩ := SpinOne.root_bounds
  have h5 : (9 / 4 : ℝ) - 1 / 20 ≤ √5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2 : SpinOne.root ^ 2 ≤ (901 / 500) ^ 2 := pow_le_pow_left₀ (by linarith) hu 2
  have h1 : 1 ≤ SpinOne.root ^ 2 := one_le_pow₀ (by linarith)
  nlinarith

/-- **Two models below `3 + √5`.** They have one index and different standard invariants. -/
theorem exists_pairModels :
    ∃ (H : Fin 2 → Type u) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (N M : ∀ k, VonNeumannAlgebra (H k)),
      (∀ k, (N k).IsIIOneFactor ∧ (M k).IsIIOneFactor ∧ IsIrreducible (N k) (M k) ∧
        5 < jonesIndex (N k) (M k) ∧ jonesIndex (N k) (M k) ≤ ENNReal.ofReal (21 / 4) ∧
        ¬ IsTemperleyLiebJones (N k) (M k) ∧
        jonesIndex (N k) (M k) = ENNReal.ofReal ((SpinOne.root ^ 2 - 1) ^ 2)) ∧
      ∀ k l, HaveIsomorphicStandardInvariants (N k) (M k) (N l) (M l) → k = l := by
  obtain ⟨H₀, _, _, _, N₀, M₀, hN₀, hM₀, hirr₀, hidx₀, h5₀, h21₀, hT₀, hd₀⟩ :=
    exists_irreducible_index_spinOne.{u}
  obtain ⟨H₁, _, _, _, N₁, M₁, hN₁, hM₁, hirr₁, hidx₁, h5₁, h21₁, hT₁, hd₁⟩ := exists_suThree.{u}
  have hsin : Real.sin (3 * Real.pi / 7) ^ 2 / Real.sin (Real.pi / 7) ^ 2 =
      (SpinOne.root ^ 2 - 1) ^ 2 := by
    rw [← div_pow, ← SuThree.β_eq_sin_div, SuThree.β, SuThree.three, SpinOne.value_apply]
    push_cast
    ring
  rw [hsin] at hidx₁
  have hne : ¬ HaveIsomorphicStandardInvariants N₀ M₀ N₁ M₁ := fun h => by
    obtain ⟨𝔄, _, _, _, _, G, hG⟩ := exists_standardInvariant hN₀ hM₀ hirr₀.1
      (by rw [hidx₀]; exact ENNReal.ofReal_ne_top)
    obtain ⟨𝔅, _, _, _, _, G', hG'⟩ := exists_standardInvariant hN₁ hM₁ hirr₁.1
      (by rw [hidx₁]; exact ENNReal.ofReal_ne_top)
    have := (finrank_box_congr h hG hG' 0 2).1
    rw [hd₀ 𝔄 G hG, hd₁ 𝔅 G' hG'] at this
    omega
  let H : Fin 2 → Type u := ![H₀, H₁]
  let g : ∀ k, NormedAddCommGroup (H k) :=
    Fin.cons (α := fun k => NormedAddCommGroup (H k)) ‹_› (Fin.cons ‹_› finZeroElim)
  let ip : ∀ k, InnerProductSpace ℂ (H k) :=
    Fin.cons (α := fun k => InnerProductSpace ℂ (H k)) ‹_› (Fin.cons ‹_› finZeroElim)
  have cs : ∀ k, CompleteSpace (H k) :=
    Fin.cons (α := fun k => CompleteSpace (H k)) ‹_› (Fin.cons ‹_› finZeroElim)
  refine ⟨H, g, ip, cs,
    Fin.cons (α := fun k => VonNeumannAlgebra (H k)) N₀ (Fin.cons N₁ finZeroElim),
    Fin.cons (α := fun k => VonNeumannAlgebra (H k)) M₀ (Fin.cons M₁ finZeroElim),
    fun k => ?_, fun k l h => ?_⟩
  · fin_cases k
    · exact ⟨hN₀, hM₀, hirr₀, h5₀, h21₀, hT₀, hidx₀⟩
    · exact ⟨hN₁, hM₁, hirr₁, h5₁, h21₁, hT₁, hidx₁⟩
  · fin_cases k <;> fin_cases l
    · rfl
    · exact absurd h hne
    · exact absurd (haveIsomorphic_symm h) hne
    · rfl

end FarTopology.Subfactor
