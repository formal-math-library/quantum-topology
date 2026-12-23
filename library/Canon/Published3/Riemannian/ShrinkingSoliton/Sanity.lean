/-
Tests for the tensor of the gradient shrinking solitons.
-/
import Canon.Lemmas.Links3.Riemannian.FlatMetric
import Canon.Published3.Riemannian.Hessian.Sanity
import Canon.Published3.Riemannian.ShrinkingSoliton
import Canon.Riemannian.Ricci.Sanity

/-!
# Tests for `Published3.Riemannian.shrinkingSolitonTensor`

* It vanishes for the Gaussian soliton, flat space with the potential `|x|² / (4τ)`, and for the
  unit sphere with a constant potential at the scale `1 / (2 (n - 1))`.
* It does not vanish for flat space with a constant potential.
* It does not depend on the coordinates.
-/

namespace Published3.Riemannian.ShrinkingSolitonSanity

open scoped ContDiff
open _root_.Riemannian (centralMetric IsMetricOn PullsBackNear)

variable {n : ℕ}

/-- Example. Flat space with the potential `|x|² / (4τ)` is a gradient shrinking soliton at the
scale `τ`, the Gaussian soliton. -/
theorem gaussian (τ : ℝ) (y v w : EuclideanSpace ℝ (Fin n)) :
    shrinkingSolitonTensor (fun _ => innerSL ℝ) (fun x => ‖x‖ ^ 2 / (4 * τ)) τ y v w = 0 := by
  rw [shrinkingSolitonTensor, FlatMetric.ricci_eq_zero, FlatMetric.hessian_gaussian,
    innerSL_apply_apply, zero_add, sub_self]

/-- Value. For a constant potential on the unit sphere, in central coordinates, the tensor is
`(n - 1 - 1 / (2τ)) g`. -/
theorem sphere (c τ : ℝ) (y v w : EuclideanSpace ℝ (Fin n)) :
    shrinkingSolitonTensor (centralMetric 1) (fun _ => c) τ y v w =
      (n - 1 - 1 / (2 * τ)) * centralMetric 1 y v w := by
  rw [shrinkingSolitonTensor, _root_.Riemannian.RicciSanity.ricci_sphere, FlatMetric.hessian_const]
  ring

/-- Example. The unit sphere of dimension `n ≥ 2` with a constant potential is a gradient shrinking
soliton at the scale `1 / (2 (n - 1))`. -/
theorem sphere_soliton (hn : 2 ≤ n) (c : ℝ) (y v w : EuclideanSpace ℝ (Fin n)) :
    shrinkingSolitonTensor (centralMetric 1) (fun _ => c) (1 / (2 * (n - 1))) y v w = 0 := by
  have h : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [sphere]
  field_simp
  ring

/-- Non-example. Flat space with a constant potential is no shrinking soliton: the tensor is
`-g / (2τ)`. -/
theorem flat (c τ : ℝ) (y v w : EuclideanSpace ℝ (Fin n)) :
    shrinkingSolitonTensor (fun _ => innerSL ℝ) (fun _ => c) τ y v w = -(inner ℝ v w / (2 * τ)) := by
  rw [shrinkingSolitonTensor, FlatMetric.ricci_eq_zero, FlatMetric.hessian_const,
    innerSL_apply_apply, zero_add, zero_sub]

/-- Property. The tensor does not depend on the coordinates. -/
theorem coordinate_invariant
    {m m' : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U U' : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)}
    (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U) (hy' : φ y ∈ U')
    (hφ : ContDiffAt ℝ ∞ φ y) (hp : PullsBackNear m m' φ y) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffAt ℝ 2 f (φ y)) (τ : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    shrinkingSolitonTensor m' f τ (φ y) (fderiv ℝ φ y v) (fderiv ℝ φ y w) =
      shrinkingSolitonTensor m (fun z => f (φ z)) τ y v w := by
  rw [shrinkingSolitonTensor, shrinkingSolitonTensor,
    _root_.Riemannian.RicciSanity.ricci_coordinate_invariant hm hm' hy hy' hφ hp,
    hessian_comp hm hm' hy hy' (hφ.of_le (by norm_cast)) hp hf, hp.self_of_nhds v w]

end Published3.Riemannian.ShrinkingSolitonSanity
