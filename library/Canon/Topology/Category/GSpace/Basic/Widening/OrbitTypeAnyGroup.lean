import Canon.Topology.Category.GSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

namespace OrbitTypeWidening

open MulAction
open scoped Pointwise

/-- The group `ℝˣ` of non-zero reals is not compact.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, The group, unnumbered (pdf p. 2).
Catalogue: ht-def-orbit-type-stratification. -/
theorem not_compactSpace_units_real : ¬ CompactSpace ℝˣ := by
  intro _
  obtain ⟨M, hM⟩ := (isCompact_range (Units.continuous_val (M := ℝ))).bddAbove
  have hu := hM ⟨Units.mk0 (|M| + 1) (by positivity), rfl⟩
  rw [Units.val_mk0] at hu
  linarith [le_abs_self M]

/-- For `ℝˣ` acting on `ℝ` by multiplication, the isotropy group of `1` is trivial.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Isotropy groups and universal
spaces, unnumbered (pdf p. 5).
Catalogue: ht-def-orbit-type-stratification. -/
theorem stabilizer_units_real_one : stabilizer ℝˣ (1 : ℝ) = ⊥ := by
  ext u
  rw [mem_stabilizer_iff, Subgroup.mem_bot, Units.smul_def, smul_eq_mul, mul_one,
    Units.val_eq_one]

/-- For `ℝˣ` acting on `ℝ` by multiplication, the isotropy group of `0` is the whole group.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Isotropy groups and universal
spaces, unnumbered (pdf p. 5).
Catalogue: ht-def-orbit-type-stratification. -/
theorem stabilizer_units_real_zero : stabilizer ℝˣ (0 : ℝ) = ⊤ := by
  ext u
  simp only [mem_stabilizer_iff, Subgroup.mem_top, smul_zero]

/-- Witness that `MulAction.orbitType` and `MulAction.orbitTypeStratum` are wider than their
source: for `ℝˣ` acting on `ℝ` by multiplication, `0` lies in the stratum `X_(G)`, `1` lies in
the free stratum `X_(e)` and not in `X_(G)`, so `(G_0) ≠ (G_1)` (the declarations, evaluated);
and `ℝˣ` is not compact, so the source's standing assumption (`G` a compact Lie group) fails of
this action.
See more: Greenlees–May, Equivariant stable homotopy theory, §1, Isotropy groups and universal
spaces, unnumbered (pdf p. 5).
Catalogue: ht-def-orbit-type-stratification. -/
theorem orbitTypeStratum_units_real_and_not_compact :
    (0 : ℝ) ∈ orbitTypeStratum ℝˣ ℝ ⊤ ∧ (1 : ℝ) ∈ orbitTypeStratum ℝˣ ℝ ⊥ ∧
      (1 : ℝ) ∉ orbitTypeStratum ℝˣ ℝ ⊤ ∧ orbitType ℝˣ ℝ 0 ≠ orbitType ℝˣ ℝ 1 ∧
      ¬ CompactSpace ℝˣ := by
  have h1 : (1 : ℝ) ∉ orbitTypeStratum ℝˣ ℝ ⊤ := by
    intro h
    obtain ⟨c, hc⟩ := Quotient.exact (h : orbitType ℝˣ ℝ (1 : ℝ) = Quotient.mk _ ⊤)
    have hc' : c • (⊤ : Subgroup ℝˣ) = stabilizer ℝˣ (1 : ℝ) := hc
    rw [(inferInstance : (⊤ : Subgroup ℝˣ).Normal).conjAct c, stabilizer_units_real_one] at hc'
    have hm : (-1 : ℝˣ) ∈ (⊤ : Subgroup ℝˣ) := Subgroup.mem_top _
    rw [hc', Subgroup.mem_bot] at hm
    have hv := congrArg Units.val hm
    rw [Units.val_neg, Units.val_one] at hv
    norm_num at hv
  have h0 : (0 : ℝ) ∈ orbitTypeStratum ℝˣ ℝ ⊤ := by
    change Quotient.mk _ (stabilizer ℝˣ (0 : ℝ)) = _
    rw [stabilizer_units_real_zero]
  refine ⟨h0, ?_, h1, fun h => h1 ?_, not_compactSpace_units_real⟩
  · change Quotient.mk _ (stabilizer ℝˣ (1 : ℝ)) = _
    rw [stabilizer_units_real_one]
  · change orbitType ℝˣ ℝ (1 : ℝ) = _
    rw [← h]
    exact h0

end OrbitTypeWidening
