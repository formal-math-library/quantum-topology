import Canon.Topology.Knot.Braid

namespace QT.Witnesses.Topology.Knot.Braid

open GeometricBraid

/-- The figure-eight braid `σ₁σ₂⁻¹σ₁σ₂⁻¹` on three strands, as a geometric braid: its strands are
the stacked Artin generators, and its closure is the figure-eight knot.
See more: Murakami, An introduction to the volume conjecture, §2.1 (Figure 4). -/
noncomputable def figureEightBraid : GeometricBraid 3 :=
  ofWord [(0, true), (1, false), (0, true), (1, false)]

/-- The figure-eight braid permutes its strands by the 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
theorem figureEightBraid_perm :
    figureEightBraid.perm 0 = 1 ∧ figureEightBraid.perm 1 = 2 ∧ figureEightBraid.perm 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The trefoil braid `σ₁³` on two strands. -/
noncomputable def trefoilBraid : GeometricBraid 2 :=
  ofWord [(0, true), (0, true), (0, true)]

/-- The trefoil braid exchanges its two strands. -/
theorem trefoilBraid_perm_zero : trefoilBraid.perm 0 = 1 := rfl

/-- The closure of `σ₁³` is a knot: both positions lie on the cycle of its permutation
through `0`. -/
theorem trefoilBraid_sameCycle : ∀ j, Equiv.Perm.SameCycle trefoilBraid.perm 0 j := by
  intro j
  fin_cases j
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ⟨1, by simpa using trefoilBraid_perm_zero⟩

end QT.Witnesses.Topology.Knot.Braid
