/-
Germs of a shadow on the border of the region inside a loop.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.Germs

/-!
# Germs on the border

Where the plate ends under a wall the two together make up a disc, also where the wall changes
its side; where two walls cross over a reflex corner of the plate they make up a triple line.

* `HandleCalculus.Shadow.hasGerm_bentPlane`, `hasGerm_borderSwitch`: the discs.
* `HandleCalculus.Shadow.hasGerm_borderCrossing`: the triple line.
-/

noncomputable section

open Set Function Topology Canon Canon.Ends

namespace HandleCalculus.Shadow

/-- Half of the plane with a wing on its edge. -/
theorem hasGerm_bentPlane :
    HasGerm {y | y 3 = 0 ∧ ((y 2 = 0 ∧ 0 ≤ y 1) ∨ (y 1 = 0 ∧ 0 ≤ y 2))} 0 discCone := by
  refine hasGerm_plane.of_aut
    ((isPLAut_shearCoord 1 (f := fun y => -1 * y 2) (by simp)
      (isPiecewiseAffineOn_const_mul (-1) (isPiecewiseAffineOn_coord 2))).trans
    (isPLAut_shearCoord 2 (f := fun y => min (y 1) 0) (by simp)
      ((isPiecewiseAffineOn_coord 1).min (isPiecewiseAffineOn_const 0 _))))
    (by ext i; fin_cases i <;> simp) fun y => ?_
  simp
  grind

/-- Half of the plane with a wing on its edge that changes side, for slope one. -/
theorem hasGerm_borderSwitch_one : HasGerm
    {y | (y 2 = 0 ∧ y 3 = 0 ∧ 0 ≤ y 1) ∨ (y 1 = 0 ∧ ((y 3 = 0 ∧ ((0 ≤ y 2 ∧ y 2 ≤ y 0) ∨
      (y 0 ≤ y 2 ∧ y 2 ≤ 0))) ∨ (y 2 = y 0 ∧ 0 ≤ y 3)))} 0 discCone := by
  refine hasGerm_bentPlane.of_aut (((isPLAut_shearCoord 3 (f := fun y => |y 2|) (by simp)
    (isPiecewiseAffineOn_absCoord 2)).trans
    (isPLAut_shearCoord 2
      (f := fun y => -1 * max (-1 * max (y 3) 0) (min (y 0) (max (y 3) 0))) (by simp)
      (isPiecewiseAffineOn_const_mul (-1) ((isPiecewiseAffineOn_const_mul (-1)
        ((isPiecewiseAffineOn_coord 3).max (isPiecewiseAffineOn_const 0 _))).max
        ((isPiecewiseAffineOn_coord 0).min
          ((isPiecewiseAffineOn_coord 3).max (isPiecewiseAffineOn_const 0 _))))))).trans
    (isPLAut_permCoord (Equiv.swap 2 3))) (by ext i; fin_cases i <;> simp) fun y => ?_
  simp [Equiv.swap_apply_def]
  grind

/-- Half of the plane with a wing on its edge that changes side. -/
theorem hasGerm_borderSwitch {k : ℝ} (hk : k ≠ 0) : HasGerm
    {y | (y 2 = 0 ∧ y 3 = 0 ∧ 0 ≤ y 1) ∨ (y 1 = 0 ∧ ((y 3 = 0 ∧ ((0 ≤ y 2 ∧ y 2 ≤ k * y 0) ∨
      (k * y 0 ≤ y 2 ∧ y 2 ≤ 0))) ∨ (y 2 = k * y 0 ∧ 0 ≤ y 3)))} 0 discCone :=
  hasGerm_borderSwitch_one.of_aut (isPLAut_scaleCoord 0 k hk) (by ext i; fin_cases i <;> simp)
    fun y => by simp

/-- Three quarters of the plane with wings to its two sides on the lines of the quarters. -/
theorem hasGerm_borderCrossing : HasGerm
    {y | y 3 = 0 ∧ ((y 2 = 0 ∧ (y 0 ≤ 0 ∨ y 1 ≤ 0)) ∨ (y 1 = 0 ∧ 0 ≤ y 2) ∨
      (y 0 = 0 ∧ y 2 ≤ 0))} 0 tripleLineCone := by
  refine hasGerm_wing.of_aut (((((((isPLAut_shearCoord 2 (f := fun y => y 1) (by simp)
    (isPiecewiseAffineOn_coord 1)).trans
    (isPLAut_scaleCoord 1 (-1) (by norm_num))).trans
    (isPLAut_shearCoord 1 (f := fun y => min (y 2) 0) (by simp)
      ((isPiecewiseAffineOn_coord 2).min (isPiecewiseAffineOn_const 0 _)))).trans
    (isPLAut_shearCoord 2 (f := fun y => min (y 1) 0) (by simp)
      ((isPiecewiseAffineOn_coord 1).min (isPiecewiseAffineOn_const 0 _)))).trans
    (isPLAut_shearCoord 0 (f := fun y => -1 * y 2) (by simp)
      (isPiecewiseAffineOn_const_mul (-1) (isPiecewiseAffineOn_coord 2)))).trans
    (isPLAut_shearCoord 2 (f := fun y => max (y 0) 0) (by simp)
      ((isPiecewiseAffineOn_coord 0).max (isPiecewiseAffineOn_const 0 _)))).trans
    ((isPLAut_scaleCoord 1 (-1) (by norm_num)).trans
      (isPLAut_permCoord (Equiv.swap 1 2)))) (by ext i; fin_cases i <;> simp) fun y => ?_
  simp [Equiv.swap_apply_def]
  grind

end HandleCalculus.Shadow
