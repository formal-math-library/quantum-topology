import Canon.Topology.Compactness.Paracompact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.BigOperators.Fin

namespace PartitionOfUnity.Widening

open Set Function

noncomputable def ramp : C(ℝ, ℝ) :=
  ⟨fun x => max 0 (min 1 x), continuous_const.max (continuous_const.min continuous_id)⟩

theorem ramp_le_one (x : ℝ) : ramp x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem tsupport_ramp_subset : tsupport ramp ⊆ Ici 0 := by
  refine closure_minimal (fun x hx => ?_) isClosed_Ici
  by_contra h
  simp only [mem_Ici, not_le] at h
  refine hx ?_
  show max 0 (min 1 x) = 0
  rw [min_eq_right (by linarith), max_eq_left h.le]

theorem tsupport_one_sub_ramp_subset : tsupport (1 - ramp : C(ℝ, ℝ)) ⊆ Iic 1 := by
  refine closure_minimal (fun x hx => ?_) isClosed_Iic
  by_contra h
  simp only [mem_Iic, not_le] at h
  refine hx ?_
  show 1 - max 0 (min 1 x) = 0
  rw [min_eq_left h.le, max_eq_right zero_le_one, sub_self]

noncomputable def rampOnRay : PartitionOfUnity (Fin 1) ℝ (Ici 1) where
  toFun := ![ramp]
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i := ContinuousMap.le_def.2 fun x => by
    fin_cases i
    exact le_max_left _ _
  sum_eq_one' x hx := by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_one]
    show max 0 (min 1 x) = 1
    rw [min_eq_left (mem_Ici.1 hx), max_eq_right zero_le_one]
  sum_le_one' x := by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_one]
    exact ramp_le_one x

theorem rampOnRay_isSubordinateToCover :
    rampOnRay.IsSubordinateToCover ![Ioi (-1 : ℝ), Iio 0] := by
  intro i
  fin_cases i
  refine ⟨0, tsupport_ramp_subset.trans fun x (hx : 0 ≤ x) => ?_⟩
  show (-1 : ℝ) < x
  linarith

theorem rampOnRay_not_sum_eq_one :
    ∑ᶠ i, rampOnRay i 0 = 0 ∧ ¬ ∀ x : ℝ, ∑ᶠ i, rampOnRay i x = 1 := by
  have h0 : ∑ᶠ i, rampOnRay i 0 = 0 := by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_one]
    show max 0 (min 1 (0 : ℝ)) = 0
    simp
  refine ⟨h0, fun h => ?_⟩
  have := h 0
  rw [h0] at this
  exact zero_ne_one this

theorem Ici_one_ne_univ : Ici (1 : ℝ) ≠ univ := fun h => by
  have : (0 : ℝ) ∈ Ici (1 : ℝ) := h ▸ mem_univ _
  exact absurd (mem_Ici.1 this) (by norm_num)

noncomputable def rampPair : PartitionOfUnity (Fin 2) ℝ where
  toFun := ![ramp, 1 - ramp]
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i := ContinuousMap.le_def.2 fun x => by
    fin_cases i
    · exact le_max_left _ _
    · simpa using ramp_le_one x
  sum_eq_one' x _ := by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    simp
  sum_le_one' x := by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    simp

theorem rampPair_isSubordinateToCover :
    rampPair.IsSubordinateToCover ![Ici (0 : ℝ), Iic 1] := by
  intro i
  fin_cases i
  · exact ⟨0, tsupport_ramp_subset⟩
  · exact ⟨1, tsupport_one_sub_ramp_subset⟩

theorem closedPair_covers (x : ℝ) : ∃ a, x ∈ (![Ici (0 : ℝ), Iic 1] : Fin 2 → Set ℝ) a := by
  rcases le_total 0 x with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, show x ≤ 1 by linarith⟩

theorem closedPair_not_isOpen :
    ¬ ∀ a, IsOpen ((![Ici (0 : ℝ), Iic 1] : Fin 2 → Set ℝ) a) := by
  intro h
  have h0 : IsOpen (Ici (0 : ℝ)) := h 0
  rcases isClopen_iff.1 ⟨isClosed_Ici, h0⟩ with h' | h'
  · have : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
    rw [h'] at this
    exact this
  · have : (-1 : ℝ) ∈ Ici (0 : ℝ) := h' ▸ mem_univ _
    exact absurd (mem_Ici.1 this) (by norm_num)

theorem printed_case_univ (ι X : Type*) [TopologicalSpace X] :
    PartitionOfUnity ι X = PartitionOfUnity ι X univ :=
  rfl

end PartitionOfUnity.Widening
