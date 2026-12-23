import Canon.Topology.Knot.ColoredJones.Partition
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra

noncomputable section

open scoped Manifold

namespace IGWidening

/-- The adjoint action of `ℝˣ` on its Lie algebra `T₁ ℝˣ ≅ ℝ`: trivial, since `x ↦ g x g⁻¹` is
the identity of the commutative group `ℝˣ`.
See more: atiyah-tqft-1988, §3.2 c), p. 185, prose.
Catalogue: qt-def-the-group-ig. -/
def adUnits : LieGroup.AdjointAction 𝓘(ℝ, ℝ) ℝˣ where
  toHom := 1
  apply_ofAdd g A := by
    have hc : (fun x : ℝˣ => g * x * g⁻¹) = id :=
      funext fun x => show g * x * g⁻¹ = x by rw [mul_comm g x, mul_inv_cancel_right]
    rw [hc, mfderiv_id]
    rfl

/-- The definition evaluated at `G = ℝˣ`: in `IG = ℝ ⋊ ℝˣ`, `(1, -1)(2, 3) = (3, -3)`.
See more: atiyah-tqft-1988, §3.2 c), p. 185, prose.
Catalogue: qt-def-the-group-ig. -/
theorem ig_mul :
    (⟨Multiplicative.ofAdd (1 : ℝ), -1⟩ : LieGroup.IG adUnits) *
        ⟨Multiplicative.ofAdd (2 : ℝ), Units.mk0 3 three_ne_zero⟩ =
      ⟨Multiplicative.ofAdd (3 : ℝ), Units.mk0 (-3) (by norm_num)⟩ := by
  ext
  · show (1 : ℝ) + 2 = 3
    norm_num
  · show ((-1 * Units.mk0 (3 : ℝ) three_ne_zero : ℝˣ) : ℝ) = -3
    simp

/-- The source's standing assumption fails at this instance: `ℝˣ` is not compact.
See more: atiyah-tqft-1988, §3.2 c), p. 185, prose.
Catalogue: qt-def-the-group-ig. -/
theorem not_compactSpace_units : ¬ CompactSpace ℝˣ := by
  intro h
  obtain ⟨b, hb⟩ := (isCompact_range (Units.continuous_val (M := ℝ))).bddAbove
  have hpos : |b| + 1 ≠ 0 := by positivity
  have := hb ⟨Units.mk0 (|b| + 1) hpos, rfl⟩
  simp only [Units.val_mk0] at this
  linarith [le_abs_self b]

end IGWidening

end
