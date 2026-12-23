import Canon.Topology.Category.GSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

namespace IsotropyWidening

open MulAction

/-- The swap of `0` and `1`, acting on `ℝ` through `Equiv.Perm ℝ`, is not continuous.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Isotropy groups and universal
spaces, unnumbered (pdf p. 5).
Catalogue: ht-def-isotropy-group-stabilizer. -/
theorem not_continuous_swap_smul : ¬ Continuous fun x : ℝ => Equiv.swap (0 : ℝ) 1 • x := by
  intro hf
  have hS : IsClosed ({x : ℝ | Equiv.swap (0 : ℝ) 1 • x = x} ∪ {1}) :=
    (isClosed_eq hf continuous_id).union isClosed_singleton
  have hsub : ({0}ᶜ : Set ℝ) ⊆ {x : ℝ | Equiv.swap (0 : ℝ) 1 • x = x} ∪ {1} := by
    intro x hx0
    by_cases hx1 : x = 1
    · exact Or.inr hx1
    · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hx0 hx1)
  have h0 : (0 : ℝ) ∈ {x : ℝ | Equiv.swap (0 : ℝ) 1 • x = x} ∪ {1} :=
    hS.closure_subset_iff.2 hsub ((dense_compl_singleton (0 : ℝ)).closure_eq ▸ Set.mem_univ 0)
  rcases h0 with h0 | h0
  · have h : Equiv.swap (0 : ℝ) 1 0 = 0 := h0
    rw [Equiv.swap_apply_left] at h
    exact one_ne_zero h
  · exact zero_ne_one (Set.mem_singleton_iff.1 h0)

/-- Example showing that `MulAction.stabilizer` is more general than its source. The isotropy
group of `0` under `Equiv.Perm ℝ` contains the swap of `1` and `2`, and does not contain the
swap of `0` and `1`. Moreover, for no topology on `Equiv.Perm ℝ` is the action on `ℝ`
continuous. So this action fails the source's standing assumption that we have a `G`-space with
`G` a compact Lie group.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Isotropy groups and universal
spaces, unnumbered.
Catalogue: ht-def-isotropy-group-stabilizer. -/
theorem stabilizer_perm_real_and_not_gSpace :
    Equiv.swap (1 : ℝ) 2 ∈ stabilizer (Equiv.Perm ℝ) (0 : ℝ) ∧
      Equiv.swap (0 : ℝ) 1 ∉ stabilizer (Equiv.Perm ℝ) (0 : ℝ) ∧
      ¬ ∃ _ : TopologicalSpace (Equiv.Perm ℝ), ContinuousSMul (Equiv.Perm ℝ) ℝ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_stabilizer_iff]
    exact Equiv.swap_apply_of_ne_of_ne (by norm_num) (by norm_num)
  · rw [mem_stabilizer_iff]
    change Equiv.swap (0 : ℝ) 1 0 ≠ 0
    rw [Equiv.swap_apply_left]
    exact one_ne_zero
  · rintro ⟨_, _⟩
    exact not_continuous_swap_smul (continuous_const_smul _)

/-- The group `ℝˣ` of non-zero reals is not compact.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, The group, unnumbered (pdf p. 2).
Catalogue: ht-def-isotropy-group-stabilizer. -/
theorem not_compactSpace_units_real : ¬ CompactSpace ℝˣ := by
  intro _
  obtain ⟨M, hM⟩ := (isCompact_range (Units.continuous_val (M := ℝ))).bddAbove
  have hu := hM ⟨Units.mk0 (|M| + 1) (by positivity), rfl⟩
  rw [Units.val_mk0] at hu
  linarith [le_abs_self M]

/-- Witness that `MulAction.stabilizer` is wider than its source: for `ℝˣ` acting on `ℝ` by
multiplication, `G_1` is trivial and `G_0` is the whole group (the declaration, evaluated), and
`ℝˣ` is not compact, so the source's standing assumption (`G` a compact Lie group) fails of it.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Isotropy groups and universal
spaces, unnumbered (pdf p. 5).
Catalogue: ht-def-isotropy-group-stabilizer. -/
theorem stabilizer_units_real_and_not_compact :
    stabilizer ℝˣ (1 : ℝ) = ⊥ ∧ stabilizer ℝˣ (0 : ℝ) = ⊤ ∧ ¬ CompactSpace ℝˣ := by
  refine ⟨?_, ?_, not_compactSpace_units_real⟩
  · ext u
    rw [mem_stabilizer_iff, Subgroup.mem_bot, Units.smul_def, smul_eq_mul, mul_one,
      Units.val_eq_one]
  · ext u
    simp only [mem_stabilizer_iff, Subgroup.mem_top, smul_zero]

end IsotropyWidening
