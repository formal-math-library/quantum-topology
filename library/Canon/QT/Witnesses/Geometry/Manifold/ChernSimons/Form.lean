import Canon.Geometry.Manifold.ChernSimons.Form
import Canon.Geometry.Manifold.ChernSimons.Form.Sanity
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open Set MeasureTheory
open scoped Manifold ContDiff EuclideanSpace

noncomputable section

namespace QT.Witnesses.Geometry.Manifold.ChernSimons.Form

variable (n : ℕ)

/-- The standard orientation of the inner product space `ℝⁿ`: that of the standard basis. -/
def stdOrientation : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation

/-- The volume form `dx⁰ ∧ ⋯ ∧ dxⁿ⁻¹` of `ℝⁿ`, the determinant in the standard basis, as a
continuous alternating `n`-form (Hadamard's inequality gives the bound). -/
def volForm : EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ :=
  (stdOrientation n).volumeForm.mkContinuous 1 fun m ↦ by
    simpa only [Real.norm_eq_abs, one_mul] using (stdOrientation n).abs_volumeForm_apply_le m

/-- The volume form is `1` on the standard basis `e₀, …, eₙ₋₁`. -/
theorem volForm_std : volForm n (fun i ↦ EuclideanSpace.single i (1 : ℝ)) = 1 := by
  have hb : (fun i ↦ EuclideanSpace.single i (1 : ℝ)) =
      ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis :=
    funext fun i ↦ by rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  unfold volForm
  rw [AlternatingMap.coe_mkContinuous,
    (stdOrientation n).volumeForm_robust (EuclideanSpace.basisFun (Fin n) ℝ) rfl, hb,
    Module.Basis.det_self]

/-- On the model space `ℝⁿ` the change of tangent coordinates between any two points is the
identity: the only chart is the identity. -/
theorem tangentCoordChange_euclidean (x y : EuclideanSpace ℝ (Fin n)) :
    tangentCoordChange (𝓡 n) x y y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [tangentCoordChange_def]
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.id_comp, id_eq, (𝓡 n).range_eq_univ, fderivWithin_univ, fderiv_id]

/-- The standard orientation of the smooth manifold `ℝⁿ`: every chart has sign `+1`. -/
def euclideanOrientation : HQFT.ManifoldOrientation (𝓡 n) (EuclideanSpace ℝ (Fin n)) where
  sign _ := 1
  eventually_coherent x := Filter.Eventually.of_forall fun y ↦ by
    rw [tangentCoordChange_euclidean]
    simp

/-- The chart law, left side: the single chart of `ℝⁿ` is the identity, so the pushed-forward
restricted Lebesgue measure is Lebesgue measure. -/
theorem volume_map_extChartAt (x : EuclideanSpace ℝ (Fin n)) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (chartAt (EuclideanSpace ℝ (Fin n)) x).source).map (extChartAt (𝓡 n) x) = volume := by
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source,
    Measure.restrict_univ, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Measure.map_id]

/-- The chart coefficient `ν(∂₀, …, ∂ₙ₋₁)` of the volume form is `1` at every point of `ℝⁿ`. -/
theorem coeff_eq_one (x y : EuclideanSpace ℝ (Fin n)) :
    volForm n (fun i ↦ tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm y)
      ((extChartAt (𝓡 n) x).symm y) (EuclideanSpace.single i 1)) = 1 := by
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    tangentCoordChange_euclidean, ContinuousLinearMap.id_apply, volForm_std]

/-- The density `|ν(∂₀, …, ∂ₙ₋₁)|` of the chart law is `1` at every point of `ℝⁿ`. -/
theorem density_eq_one (x y : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal |volForm n fun i ↦ tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm y)
      ((extChartAt (𝓡 n) x).symm y) (EuclideanSpace.single i 1)| = 1 := by
  rw [coeff_eq_one, abs_one, ENNReal.ofReal_one]

/-- The chart law, right side: Lebesgue measure with density `|ν| = 1` is Lebesgue measure. -/
theorem volume_withDensity (x : EuclideanSpace ℝ (Fin n)) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (extChartAt (𝓡 n) x).target).withDensity (fun y ↦ ENNReal.ofReal |volForm n fun i ↦
        tangentCoordChange (𝓡 n) x ((extChartAt (𝓡 n) x).symm y) ((extChartAt (𝓡 n) x).symm y)
          (EuclideanSpace.single i 1)|) = volume := by
  simp only [density_eq_one]
  rw [withDensity_const, one_smul, extChartAt_model_space_eq_id, PartialEquiv.refl_target,
    Measure.restrict_univ]

/-- Euclidean `ℝⁿ` with its standard orientation, the volume form `dx⁰ ∧ ⋯ ∧ dxⁿ⁻¹` and Lebesgue
measure `μ = |ν|`, as an `OrientedVolumeN n`; the chart coefficient of `ν` is the constant `1`. -/
def euclideanVolume :
    _root_.ChernSimons.OrientedVolumeN n (𝓡 n) (EuclideanSpace ℝ (Fin n))
      (euclideanOrientation n) where
  μ := volume
  ν _ := volForm n
  pos x := by
    show 0 < (((1 : ℤˣ) : ℤ) : ℝ) * volForm n (fun i ↦ EuclideanSpace.single i 1)
    rw [volForm_std]
    simp
  map_chart x := (volume_map_extChartAt n x).trans (volume_withDensity n x).symm
  continuousOn_chart x := continuousOn_const.congr fun y _ ↦ coeff_eq_one n x y

/-- Euclidean `ℝ³` as an `OrientedVolumeN`: the standard orientation, the volume form
`dx⁰ ∧ dx¹ ∧ dx²` and Lebesgue measure `μ = |ν|`. -/
def euclideanVolume₃ :
    _root_.ChernSimons.OrientedVolumeN 3 (𝓡 3) (EuclideanSpace ℝ (Fin 3))
      (euclideanOrientation 3) :=
  euclideanVolume 3

/-- The measure of the model is Lebesgue measure. -/
theorem euclideanVolume₃_μ : euclideanVolume₃.μ = volume := rfl

/-- The volume form of the model is `1` on the standard frame at every point. -/
theorem euclideanVolume₃_ν_std (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanVolume₃.ν x (fun i ↦ EuclideanSpace.single i 1) = 1 := volForm_std 3

/-- The model's volume form is not zero (it is `1` on the standard frame). -/
theorem euclideanVolume₃_ν_ne_zero (x : EuclideanSpace ℝ (Fin 3)) : euclideanVolume₃.ν x ≠ 0 :=
  fun h ↦ by
    have := euclideanVolume₃_ν_std x
    rw [h] at this
    exact zero_ne_one (α := ℝ) this

/-- The orientation of the model is the standard one: sign `+1` at every point. -/
theorem euclideanOrientation_sign (x : EuclideanSpace ℝ (Fin n)) :
    (euclideanOrientation n).sign x = 1 := rfl

end QT.Witnesses.Geometry.Manifold.ChernSimons.Form
