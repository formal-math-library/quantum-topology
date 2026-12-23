import Canon.Topology.Category.GSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

namespace SingularWidening

open MulAction

/-- The swap of `0` and `1`, acting on `ℝ` through `Equiv.Perm ℝ`, is not continuous.
See more: Greenlees–May, Equivariant stable homotopy theory, p. 44, prose (pdf p. 44).
Catalogue: ht-def-singular-subspace-of-a-g-space. -/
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

/-- Witness that `MulAction.singularSubspace` is wider than its source: for `Equiv.Perm ℝ` acting
on `ℝ`, every point is singular (the point `x` is fixed by the swap of `x + 1` and `x + 2`), and
for no topology on `Equiv.Perm ℝ` is the action on `ℝ` (usual topology) continuous, so the source's
`G`-spaces
(topological, with a continuous action) do not include it.
See more: Greenlees–May, Equivariant stable homotopy theory, p. 44, prose (pdf p. 44).
Catalogue: ht-def-singular-subspace-of-a-g-space. -/
theorem singularSubspace_perm_real_and_not_gSpace :
    singularSubspace (Equiv.Perm ℝ) ℝ = Set.univ ∧
      ¬ ∃ _ : TopologicalSpace (Equiv.Perm ℝ), ContinuousSMul (Equiv.Perm ℝ) ℝ := by
  refine ⟨Set.eq_univ_of_forall fun x => ?_, ?_⟩
  · change stabilizer _ x ≠ ⊥
    intro hx
    have h : Equiv.swap (x + 1) (x + 2) ∈ stabilizer (Equiv.Perm ℝ) x := by
      rw [mem_stabilizer_iff]
      exact Equiv.swap_apply_of_ne_of_ne (by linarith) (by linarith)
    rw [hx, Subgroup.mem_bot] at h
    have h' := congrArg (fun σ : Equiv.Perm ℝ => σ (x + 1)) h
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at h'
    linarith
  · rintro ⟨_, _⟩
    exact not_continuous_swap_smul (continuous_const_smul _)

/-- The group `ℝˣ` of non-zero reals is not compact.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, The group, unnumbered (pdf p. 2).
Catalogue: ht-def-singular-subspace-of-a-g-space. -/
theorem not_compactSpace_units_real : ¬ CompactSpace ℝˣ := by
  intro _
  obtain ⟨M, hM⟩ := (isCompact_range (Units.continuous_val (M := ℝ))).bddAbove
  have hu := hM ⟨Units.mk0 (|M| + 1) (by positivity), rfl⟩
  rw [Units.val_mk0] at hu
  linarith [le_abs_self M]

/-- Witness that `MulAction.singularSubspace` is wider than its source: for `ℝˣ` acting on `ℝ` by
multiplication, `SX = {0}` (the declaration, evaluated), and `ℝˣ` is not compact, so the
source's standing assumption (`G` a compact Lie group) fails of this action.
See more: Greenlees–May, Equivariant stable homotopy theory, p. 44, prose (pdf p. 44).
Catalogue: ht-def-singular-subspace-of-a-g-space. -/
theorem singularSubspace_units_real_and_not_compact :
    singularSubspace ℝˣ ℝ = {0} ∧ ¬ CompactSpace ℝˣ := by
  refine ⟨Set.ext fun x => ?_, not_compactSpace_units_real⟩
  rw [Set.mem_singleton_iff]
  change stabilizer ℝˣ x ≠ ⊥ ↔ x = 0
  constructor
  · intro h
    by_contra hx
    apply h
    ext u
    rw [mem_stabilizer_iff, Subgroup.mem_bot, Units.smul_def, smul_eq_mul]
    constructor
    · intro hu
      exact Units.val_eq_one.1 (mul_right_cancel₀ hx (hu.trans (one_mul x).symm))
    · rintro rfl
      exact one_mul x
  · rintro rfl h
    have hm : (-1 : ℝˣ) ∈ stabilizer ℝˣ (0 : ℝ) := by
      rw [mem_stabilizer_iff]
      exact smul_zero _
    rw [h, Subgroup.mem_bot] at hm
    have hv := congrArg Units.val hm
    rw [Units.val_neg, Units.val_one] at hv
    norm_num at hv

end SingularWidening
