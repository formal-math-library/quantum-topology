import Canon.AlgebraicTopology.InstantonFloer.Cobordism.Moduli
import Canon.AlgebraicTopology.InstantonFloer.Cobordism.Moduli.Sanity
import Mathlib.Topology.Instances.AddCircle.Defs

open InstantonFloer.Cobordism

namespace QT.Witnesses.AlgebraicTopology.InstantonFloer.Cobordism.Moduli

/-- The gauge class (holonomy) of the flat connection `a dθ` on the circle. -/
def holonomy : ℝ → AddCircle (1 : ℝ) := fun a => (a : AddCircle (1 : ℝ))

/-- The marked choice on a cobordism between two circles: bundle data with one instanton and no
monopole added, `B₁' = 0` representing the trivial holonomy and `B₀' = 3/2` representing the
holonomy `1/2`. -/
noncomputable def circleMarkedChoice :
    MarkedChoice (fun _ : ℕ × ℕ => True) holonomy holonomy (holonomy 0) (holonomy (1 / 2)) where
  bundle := (1, 0)
  adm_bundle := trivial
  conn₁ := 0
  conn₀ := 3 / 2
  q₁_conn₁ := rfl
  q₀_conn₀ := by
    have h : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    simp only [holonomy, h, AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- Non-degeneracy: the outgoing representative `3/2` is not the reduced one `1/2`, and the two
boundary classes differ (the holonomy `1/2` is not trivial). -/
theorem circleMarkedChoice_nondegenerate :
    circleMarkedChoice.conn₀ ≠ 1 / 2 ∧ holonomy 0 ≠ holonomy (1 / 2) := by
  refine ⟨by norm_num [circleMarkedChoice], fun h => ?_⟩
  rw [holonomy, holonomy, eq_comm, AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
    (by norm_num) (by norm_num)] at h
  norm_num at h

end QT.Witnesses.AlgebraicTopology.InstantonFloer.Cobordism.Moduli

