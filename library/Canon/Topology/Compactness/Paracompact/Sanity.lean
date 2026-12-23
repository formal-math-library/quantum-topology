import Canon.Topology.Compactness.Paracompact
import Canon.Lemmas.Topology.PartitionOfUnity.Ramp

/-!
# Tests for partitions of unity subordinate to a cover

The two-member partition of unity of the real line given by the ramp and its complement is
subordinate to the open cover `(-1, ∞)`, `(-∞, 2)` and not to `(0, ∞)`, `(-∞, 1)`, although each
member is zero outside one of the latter sets; the constant partition is not subordinate to
`(-∞, 1)`, `(0, ∞)`. Subordination in Mathlib's indexed sense implies the present one, which is
monotone in the cover, and on a paracompact Hausdorff space every open cover has a partition of
unity subordinate to it.
-/

namespace PartitionOfUnity.Sanity

open Set Function PartitionOfUnity.Ramp

universe u v w

variable {ι : Type u} {κ : Type v} {X : Type w} [TopologicalSpace X] {s : Set X}

/-- The partition of unity of the real line whose two members are the ramp
`x ↦ max 0 (min 1 x)` and its complement `x ↦ 1 - max 0 (min 1 x)`. -/
noncomputable def rampPair : PartitionOfUnity (Fin 2) ℝ where
  toFun := ![⟨fun x => max 0 (min 1 x), continuous_ramp⟩,
    ⟨fun x => 1 - max 0 (min 1 x), continuous_const.sub continuous_ramp⟩]
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i := ContinuousMap.le_def.2 fun x => by
    fin_cases i
    · exact le_max_left _ _
    · exact sub_nonneg.2 (ramp_le_one x)
  sum_eq_one' x _ := by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    exact add_sub_cancel _ _
  sum_le_one' x := by
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    exact (add_sub_cancel _ _).le

/-- The partition of unity of the real line whose only member is the constant function `1`. -/
noncomputable def constOne : PartitionOfUnity Unit ℝ where
  toFun := fun _ => ⟨fun _ => 1, continuous_const⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' _ := ContinuousMap.le_def.2 fun _ => zero_le_one
  sum_eq_one' x _ := by
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_singleton _ _
  sum_le_one' x := by
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_singleton _ _).le

/-- The ramp and its complement are subordinate to the open cover `(-1, ∞)`, `(-∞, 2)` of the
real line. -/
theorem rampPair_isSubordinateToCover :
    rampPair.IsSubordinateToCover ![Ioi (-1 : ℝ), Iio 2] := by
  intro i
  fin_cases i
  · refine ⟨0, ?_⟩
    show tsupport (fun x : ℝ => max 0 (min 1 x)) ⊆ Ioi (-1 : ℝ)
    rw [tsupport_ramp]
    exact fun x (hx : 0 ≤ x) => show (-1 : ℝ) < x by linarith
  · refine ⟨1, ?_⟩
    show tsupport (fun x : ℝ => 1 - max 0 (min 1 x)) ⊆ Iio (2 : ℝ)
    rw [tsupport_one_sub_ramp]
    exact fun x (hx : x ≤ 1) => show x < (2 : ℝ) by linarith

/-- The ramp and its complement are not subordinate to the open cover `(0, ∞)`, `(-∞, 1)`:
the ramp is zero outside `(0, ∞)`, but its closed support contains `0`. -/
theorem rampPair_not_isSubordinateToCover :
    ¬ rampPair.IsSubordinateToCover ![Ioi (0 : ℝ), Iio 1] := by
  intro h
  obtain ⟨a, ha⟩ := h 0
  have ha' : tsupport (fun x : ℝ => max 0 (min 1 x)) ⊆ (![Ioi (0 : ℝ), Iio 1] : Fin 2 → Set ℝ) a :=
    ha
  rw [tsupport_ramp] at ha'
  fin_cases a
  · exact lt_irrefl (0 : ℝ) (ha' (mem_Ici.2 le_rfl))
  · exact lt_irrefl (1 : ℝ) (ha' (mem_Ici.2 zero_le_one))

/-- Each member of the ramp pair vanishes outside a member of the cover `(0, ∞)`, `(-∞, 1)`,
to which the pair is not subordinate: closed supports, not supports, are compared. -/
theorem rampPair_support_subset_and_not_isSubordinateToCover :
    (∀ i, ∃ a, support (rampPair i) ⊆ (![Ioi (0 : ℝ), Iio 1] : Fin 2 → Set ℝ) a) ∧
      ¬ rampPair.IsSubordinateToCover ![Ioi (0 : ℝ), Iio 1] := by
  refine ⟨fun i => ?_, rampPair_not_isSubordinateToCover⟩
  fin_cases i
  · exact ⟨0, support_ramp.le⟩
  · exact ⟨1, support_one_sub_ramp.le⟩

/-- The constant partition of unity is not subordinate to the open cover `(-∞, 1)`, `(0, ∞)`
of the real line. -/
theorem constOne_not_isSubordinateToCover :
    ¬ constOne.IsSubordinateToCover ![Iio (1 : ℝ), Ioi 0] := by
  intro h
  obtain ⟨a, ha⟩ := h ()
  have ha' : tsupport (fun _ : ℝ => (1 : ℝ)) ⊆ (![Iio (1 : ℝ), Ioi 0] : Fin 2 → Set ℝ) a := ha
  rw [tsupport_const_one] at ha'
  fin_cases a
  · exact lt_irrefl (1 : ℝ) (ha' (mem_univ 1))
  · exact lt_irrefl (0 : ℝ) (ha' (mem_univ 0))

/-- A partition of unity that is subordinate to an indexed family in Mathlib's sense, member by
member, is subordinate to that family as a cover. -/
theorem isSubordinateToCover_of_isSubordinate (ρ : PartitionOfUnity ι X s) (U : ι → Set X)
    (h : ρ.IsSubordinate U) : ρ.IsSubordinateToCover U :=
  fun i => ⟨i, h i⟩

/-- Subordination passes to any cover that the given one refines. -/
theorem isSubordinateToCover_of_refines {κ' : Type*} (ρ : PartitionOfUnity ι X s)
    (U : κ → Set X) (V : κ' → Set X) (h : ρ.IsSubordinateToCover U)
    (hUV : ∀ a, ∃ b, U a ⊆ V b) : ρ.IsSubordinateToCover V := by
  intro i
  obtain ⟨a, ha⟩ := h i
  obtain ⟨b, hb⟩ := hUV a
  exact ⟨b, ha.trans hb⟩

/-- Every member of a partition of unity subordinate to `U` vanishes outside one member
of `U`. -/
theorem exists_eq_zero_of_isSubordinateToCover (ρ : PartitionOfUnity ι X s) (U : κ → Set X)
    (h : ρ.IsSubordinateToCover U) (i : ι) : ∃ a, ∀ x, x ∉ U a → ρ i x = 0 := by
  obtain ⟨a, ha⟩ := h i
  exact ⟨a, fun x hx => by_contra fun hne => hx (ha (subset_tsupport _ hne))⟩

/-- Every partition of unity is subordinate to the cover whose only member is the whole
space. -/
theorem isSubordinateToCover_univ (ρ : PartitionOfUnity ι X s) :
    ρ.IsSubordinateToCover (fun _ : Unit => (univ : Set X)) :=
  fun _ => ⟨(), subset_univ _⟩

/-- On a paracompact Hausdorff space, every open cover has a partition of unity subordinate
to it. -/
theorem exists_isSubordinateToCover [ParacompactT2Space X] (U : κ → Set X)
    (ho : ∀ a, IsOpen (U a)) (hU : ⋃ a, U a = univ) :
    ∃ ρ : PartitionOfUnity κ X, ρ.IsSubordinateToCover U := by
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho hU.ge
  exact ⟨ρ, fun i => ⟨i, hρ i⟩⟩

end PartitionOfUnity.Sanity
