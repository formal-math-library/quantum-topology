/-
The box data of two functors with the inputs of boxes on alcove diagrams.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.AlcoveBoxGraph
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Comparison.BoxDataExists

/-!
# Box data on alcove diagrams

Every label of level `K` has a diagram, the numbers of cells of one label agree modulo `N` and
the column with `N` cells carries the unit.  So two modular functors with the inputs of boxes on
alcove diagrams have the data of the comparison in genus zero.

## Main results

* `FarTopology.ConformalBlocks.AlcoveBox.exists_box`: the box is a label and not the unit.
* `FarTopology.ConformalBlocks.AlcoveBox.nonempty_boxData`: the data.
-/

noncomputable section

open KazhdanWenzl YoungDiagram QuantumGroup
open ModularFunctor (LabelSet)

namespace FarTopology.ConformalBlocks

namespace AlcoveBox

variable {N K : ℕ}

/-- **The box** is a label of level `K ≥ 1` and is not the unit. -/
theorem exists_box (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ∃ β : LevelLabel hN K, β.weight.1 = boxShift N ⟨0, by omega⟩ ∧ β ≠ LabelSet.one := by
  have h0 : ∀ i : Fin (N - 1), boxShift N ⟨0, by omega⟩ i = if (i : ℕ) = 0 then 1 else 0 :=
    fun i => by simp [boxShift]
  refine ⟨⟨boxShift N ⟨0, by omega⟩, (CartanDatum.mem_levelWeights_typeA_iff (by omega)).2
    ⟨fun i => ?_, ?_⟩⟩, rfl, fun e => ?_⟩
  · rw [h0]
    split_ifs <;> omega
  · rw [Finset.sum_congr rfl fun i _ => h0 i, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (N - 1))
      (fun i _ hi => if_neg fun h => hi (Fin.ext h)) fun h => absurd (Finset.mem_univ _) h,
      if_pos rfl]
    exact_mod_cast hK
  · have h := congrFun (congrArg (fun a : LevelLabel hN K => a.weight.1) e) ⟨0, by omega⟩
    change boxShift N ⟨0, by omega⟩ _ = (0 : ℤ) at h
    rw [h0, if_pos rfl] at h
    omega

/-- The column with `N` cells carries the unit. -/
theorem exists_alcLabel_eq_one (hN : 2 ≤ N) :
    ∃ μ : Alc N (N + K) N, alcLabel hN μ = LabelSet.one := by
  let g : ℕ → ℕ := fun i => if i < N then 1 else 0
  have hg : ∀ i j, i ≤ j → g j ≤ g i := fun i j h => by
    simp only [g]
    split_ifs <;> omega
  have hrow : ∀ i, (ofRowFun N g hg).rowLen i = g i := fun i => by
    rw [rowLen_ofRowFun]
    simp only [g]
    split_ifs <;> rfl
  have hcard : (ofRowFun N g hg).card = N := by
    rw [← sum_rowLen (colLen_ofRowFun_le N g hg), Finset.sum_congr rfl fun i hi => (hrow i).trans
      (if_pos (Finset.mem_range.1 hi))]
    simp
  refine ⟨⟨⟨_, hcard, colLen_ofRowFun_le N g hg⟩, ?_⟩, Subtype.ext (funext fun i => ?_)⟩
  · rw [hrow, hrow]
    simp only [g]
    split_ifs <;> omega
  · show ((ofRowFun N g hg).rowLen i : ℤ) - (ofRowFun N g hg).rowLen ((i : ℕ) + 1) = 0
    have := i.2
    rw [hrow, hrow]
    simp only [g]
    rw [if_pos (by omega), if_pos (by omega), sub_self]

/-- **The data of the comparison in genus zero** of two functors with the inputs of boxes on
alcove diagrams. -/
theorem nonempty_boxData {hN : 2 ≤ N} (hK : 1 ≤ K) (β : LevelLabel hN K)
    (hβ : β.weight.1 = boxShift N ⟨0, by omega⟩) {w : ℂ}
    {V W : BordismB.ModularFunctor (LevelLabel hN K)}
    (hV : HasBoxInputs β (Alc.edge N (N + K))
      (fun j (τ : Alc N (N + K) j) => LabelSet.dual (alcLabel hN τ)) theta
      ((levelFraming N K : ℂ) * levelParameter N K)
      (-(levelFraming N K : ℂ) / levelParameter N K) w V)
    (hW : HasBoxInputs β (Alc.edge N (N + K))
      (fun j (τ : Alc N (N + K) j) => LabelSet.dual (alcLabel hN τ)) theta
      ((levelFraming N K : ℂ) * levelParameter N K)
      (-(levelFraming N K : ℂ) / levelParameter N K) w W)
    (hF : HasBlockFrames) : Nonempty (BoxData V W β) := by
  have := subsingleton_alc_zero (N := N) (K := K)
  obtain ⟨u, hu⟩ := exists_alcLabel_eq_one (K := K) hN
  exact ConformalBlocks.nonempty_boxData (isBoxGraph hK β hβ) theta_ne_zero theta_dual hV hW hF
    (p := N) (by omega)
    (fun x => by
      obtain ⟨m, μ, h⟩ := exists_alcLabel_eq hN (LabelSet.dual x)
      exact ⟨m, μ, by rw [h, LabelSet.dual_dual]⟩)
    ⟨u, by rw [hu]; exact LabelSet.dual_one⟩
    fun m m' μ μ' h => modEq_of_alcLabel_eq hN (by
      have := congrArg LabelSet.dual h
      rwa [LabelSet.dual_dual, LabelSet.dual_dual] at this)

end AlcoveBox

end FarTopology.ConformalBlocks

end
