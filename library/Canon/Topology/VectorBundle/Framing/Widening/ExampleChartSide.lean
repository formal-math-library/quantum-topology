import Canon.Topology.VectorBundle.Framing
import Mathlib.Tactic.FinCases

namespace FramingChartSide

/-- The chart of a frame of the trivial plane over a point, read through the coordinate swap
`P = (x, y) ↦ (y, x)`, at the frame `D = (x, y) ↦ (2x, y)`: it is the matrix
`P · D = !![0, 1; 2, 0]`. It is `P` times the chart read through the identity (the coordinates
act on the left), and it is not that chart times `P`, which is `D · P = !![0, 2; 1, 0]` (the
coordinates acting on the right).
Catalogue: ht-def-frame-bundle. -/
theorem chart_swap_diag_left :
    ((Bundle.FrameBundle.chart (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1))
        (trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ())
        (mem_baseSet_trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ())
        (LinearEquiv.piCongrRight fun i : Fin 2 =>
          LinearEquiv.smulOfUnit (![Units.mk0 (2 : ℝ) two_ne_zero, 1] i)) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 2, 0] ∧
    Bundle.FrameBundle.chart (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1))
        (trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ())
        (mem_baseSet_trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ())
        (LinearEquiv.piCongrRight fun i : Fin 2 =>
          LinearEquiv.smulOfUnit (![Units.mk0 (2 : ℝ) two_ne_zero, 1] i)) =
      Bundle.FrameBundle.toGL 2 (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1)) *
        Bundle.FrameBundle.chart (LinearEquiv.refl ℝ (Fin 2 → ℝ))
          (trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ())
          (mem_baseSet_trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ())
          (LinearEquiv.piCongrRight fun i : Fin 2 =>
            LinearEquiv.smulOfUnit (![Units.mk0 (2 : ℝ) two_ne_zero, 1] i)) ∧
    Bundle.FrameBundle.chart (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1))
        (trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ())
        (mem_baseSet_trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ())
        (LinearEquiv.piCongrRight fun i : Fin 2 =>
          LinearEquiv.smulOfUnit (![Units.mk0 (2 : ℝ) two_ne_zero, 1] i)) ≠
      Bundle.FrameBundle.chart (LinearEquiv.refl ℝ (Fin 2 → ℝ))
          (trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ())
          (mem_baseSet_trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ())
          (LinearEquiv.piCongrRight fun i : Fin 2 =>
            LinearEquiv.smulOfUnit (![Units.mk0 (2 : ℝ) two_ne_zero, 1] i)) *
        Bundle.FrameBundle.toGL 2 (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1)) := by
  have hb := mem_baseSet_trivializationAt (Fin 2 → ℝ) (Bundle.Trivial Unit (Fin 2 → ℝ)) ()
  have h1 : ((Bundle.FrameBundle.chart (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1))
      _ hb (LinearEquiv.piCongrRight fun i : Fin 2 =>
        LinearEquiv.smulOfUnit (![Units.mk0 (2 : ℝ) two_ne_zero, 1] i)) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 2, 0] := by
    rw [Bundle.FrameBundle.chart, Bundle.FrameBundle.coe_toGL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply, LinearEquiv.smulOfUnit, Units.smul_def]
  have h2 : ((Bundle.FrameBundle.chart (LinearEquiv.refl ℝ (Fin 2 → ℝ))
      _ hb (LinearEquiv.piCongrRight fun i : Fin 2 =>
        LinearEquiv.smulOfUnit (![Units.mk0 (2 : ℝ) two_ne_zero, 1] i)) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![2, 0; 0, 1] := by
    rw [Bundle.FrameBundle.chart, Bundle.FrameBundle.coe_toGL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix'_apply, LinearEquiv.smulOfUnit, Units.smul_def]
  have h3 : ((Bundle.FrameBundle.toGL 2
      (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1)) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0] := by
    rw [Bundle.FrameBundle.coe_toGL]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply]
  refine ⟨h1, ?_, fun h => ?_⟩
  · rw [Bundle.FrameBundle.chart, Bundle.FrameBundle.chart, ← map_mul, LinearEquiv.mul_eq_trans]
    rfl
  · have h4 := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
    simp only [Units.val_mul, h1, h2, h3] at h4
    norm_num at h4

end FramingChartSide
