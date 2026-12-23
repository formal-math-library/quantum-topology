import Canon.Analysis.Complex.TopologicalRecursion.Variation
import Canon.Analysis.Complex.TopologicalRecursion.Variation.Sanity

open Complex Filter Set Topology Manifold
open scoped ContDiff Real

noncomputable section

namespace QT.Witnesses.Analysis.Complex.TopologicalRecursion.Variation

open _root_.TopologicalRecursion _root_.TopologicalRecursion.Sanity

/-- The Airy curve `x = z²`, `y = z` shifted in `y`: `x_t(z) = z²`, `y_t(z) = z + t`, so
`δx|_z = 0`, `δy|_z = 1`. The curve `y = √x + t` keeps its branch point at `z = 0`. -/
def airyShiftY : SpectralCurveDeformation ℂ where
  x _ z := z ^ 2
  y t z := z + t
  meromorphicAt_x _ _ := meromorphicAt_complex (by fun_prop)
  meromorphicAt_y _ _ := meromorphicAt_complex (by fun_prop)
  analyticAt_x := Eventually.of_forall fun _ =>
    analyticAt_chart_complex (fun _ z => z ^ 2) (analyticAt_snd.pow 2)
  analyticAt_y := Eventually.of_forall fun _ =>
    analyticAt_chart_complex (fun t z => z + t) (analyticAt_snd.add analyticAt_fst)
  meromorphicAt_variationAt_x _ :=
    meromorphicAt_variationAt_complex (fun _ => 0) (fun z => hasDerivAt_const 0 (z ^ 2))
      (by fun_prop)
  meromorphicAt_variationAt_y _ := meromorphicAt_variationAt_complex (fun _ => 1)
    (fun z => (hasDerivAt_id 0).const_add z) (by fun_prop)

/-- The variation form of the Airy shift is `Ω = -δy dx = -2z dz`, vanishing at the branch
point. -/
theorem variationForm_airyShiftY (z : ℂ) : airyShiftY.variationForm z = -(2 * z) := by
  have hy : variationAt airyShiftY.y z = 1 :=
    ((hasDerivAt_id (0 : ℂ)).const_add z).deriv.trans (by simp)
  have hx : variationAt airyShiftY.x z = 0 := (hasDerivAt_const (0 : ℂ) (z ^ 2)).deriv
  simp only [SpectralCurveDeformation.variationForm, hy, hx, extChartAt_complex,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, zero_mul, sub_zero, one_mul]
  show -deriv (fun z : ℂ => z ^ 2) z = -(2 * z)
  simp

/-- The Airy shift is a genuine deformation: its variation form is not zero. -/
theorem variationForm_airyShiftY_ne_zero : airyShiftY.variationForm ≠ 0 := fun h => by
  have := congrFun h 1
  rw [variationForm_airyShiftY] at this
  norm_num at this

end QT.Witnesses.Analysis.Complex.TopologicalRecursion.Variation

