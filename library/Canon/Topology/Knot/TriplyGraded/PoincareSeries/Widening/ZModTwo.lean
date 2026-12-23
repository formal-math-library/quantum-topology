import Canon.Topology.Knot.TriplyGraded.PoincareSeries
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace TriplyGraded.WideningProbe

/-- Dimension `1` in tridegree `(0, 0, 0)`, `0` elsewhere. -/
def lineDim (d : ℤ × ℤ × ℤ) : ℕ := if d = 0 then 1 else 0

/-- The family `Fin (lineDim d) → ZMod 2` has support bounded below by `(0, 0, 0)`. -/
theorem lineDim_bound : ∃ m : ℤ × ℤ × ℤ, ∀ d, Nontrivial (Fin (lineDim d) → ZMod 2) →
    m ≤ (d.1 + 2 * d.2.1 + d.2.2, d.2.1, d.2.2) := by
  refine ⟨0, fun d hd => ?_⟩
  by_cases h : d = 0
  · subst h; exact le_rfl
  · obtain ⟨f, g, hfg⟩ := hd
    exact absurd (funext fun i => (i.cast (by simp [lineDim, h])).elim0) hfg

/-- Over `ZMod 2`, a field of characteristic `2` (not `ℚ`), the line in tridegree `(0, 0, 0)`
has the series `single 0 1`. -/
theorem poincareSeries_zmodTwo_line :
    ringChar (ZMod 2) = 2 ∧
      poincareSeries (ZMod 2) (fun d => Fin (lineDim d) → ZMod 2) lineDim_bound =
        HahnSeries.single 0 1 := by
  refine ⟨ZMod.ringChar_zmod_n 2, ?_⟩
  ext ⟨e, b, f⟩
  show ((Module.finrank (ZMod 2) (Fin (lineDim (e - 2 * b - f, b, f)) → ZMod 2) : ℕ) : ℤ) = _
  rw [Module.finrank_fin_fun, HahnSeries.coeff_single]
  simp only [lineDim, Prod.mk_eq_zero, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  split_ifs <;> first | rfl | omega

end TriplyGraded.WideningProbe
