import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.DiagonalLoop.Stages

/-!
# The diagonal loop in the coordinates of the upper handlebody

The inverse of the coordinates of the upper handlebody of a plat, and the loop at a small height
round the ends `(-1, -1)` and `(1, 1)` in these coordinates, framed towards larger heights.

## Main results

* `Canon.PlatModel.handlebodyMap_handlebodyCoord`
* `Canon.Skein.TwicePuncturedDisc.DiagonalLoop.handlebodyCoord_diagonalPoint`
-/

noncomputable section

open scoped ContDiff Topology
open Real Set Function
open Canon.Skein.TwicePuncturedDisc.DiagonalLoop (shrinkSpace shrinkSpace_zero contDiff_shrinkSpace)

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The coordinates `(y, log r)` and angle of a point of the upper half space, after the inverse
of the straightening. -/
def stretchedCoord (q : E) : (ℝ × ℝ) × ℝ :=
  ((q 1, 1 / 2 * log (((verticalStretch (q 2))⁻¹ * q 0) ^ 2 + q 2 ^ 2)),
    1 / 2 + arctan ((verticalStretch (q 2))⁻¹ * q 0 / q 2) / π)

/-- The inverse of `handlebodyMap` on the upper half space. -/
def handlebodyCoord (q : E) : (ℝ × ℝ) × ℝ := shrinkSpace 0 (stretchedCoord q)

/-- The coordinates of a point above the plane give it back. -/
theorem handlebodyMap_handlebodyCoord {q : E} (hq : 0 < q 2) :
    handlebodyMap (handlebodyCoord q) = q := by
  have hsum : 0 < ((verticalStretch (q 2))⁻¹ * q 0) ^ 2 + q 2 ^ 2 := by positivity
  set X := (verticalStretch (q 2))⁻¹ * q 0 with hX
  have hexp : exp (1 / 2 * log (X ^ 2 + q 2 ^ 2)) = √(X ^ 2 + q 2 ^ 2) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hsum, mul_comm]
  have hk : √(X ^ 2 + q 2 ^ 2) = q 2 * √(1 + (X / q 2) ^ 2) := by
    rw [show X ^ 2 + q 2 ^ 2 = q 2 ^ 2 * (1 + (X / q 2) ^ 2) by field_simp; ring,
      sqrt_mul (sq_nonneg _), sqrt_sq hq.le]
  have ha : π * (1 / 2 + arctan (X / q 2) / π) = arctan (X / q 2) + π / 2 := by
    field_simp
    ring
  have hpos : 0 < √(1 + (X / q 2) ^ 2) := sqrt_pos.2 (by positivity)
  have hhalf : halfSpacePoint (((q 1, 1 / 2 * log (X ^ 2 + q 2 ^ 2)),
      1 / 2 + arctan (X / q 2) / π)) = !₂[X, q 1, q 2] := by
    ext i
    fin_cases i <;>
      simp [halfSpacePoint, -one_div, hexp, ha, cos_add_pi_div_two, sin_add_pi_div_two, sin_arctan,
        cos_arctan, hk] <;> field_simp
  rw [handlebodyMap, handlebodyCoord, shrinkSpace_zero]
  simp only [stretchedCoord, (discStretch_discShrink _).1, ← hX]
  rw [hhalf, straighten_apply]
  ext i
  fin_cases i <;> simp [hX, (verticalStretch_pos (q 2)).ne']

lemma contDiffAt_stretchedCoord {q : E} (hq : 0 < q 2) : ContDiffAt ℝ ∞ stretchedCoord q := by
  have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun v : E => v j) q := fun j => by fun_prop
  have hX : ContDiffAt ℝ ∞ (fun v : E => (verticalStretch (v 2))⁻¹ * v 0) q :=
    ((contDiff_verticalStretch.contDiffAt.comp q (hc 2)).inv (verticalStretch_pos _).ne').mul (hc 0)
  have hne : ((verticalStretch (q 2))⁻¹ * q 0) ^ 2 + q 2 ^ 2 ≠ 0 := by positivity
  exact ((hc 1).prodMk (contDiffAt_const.mul (((hX.pow 2).add ((hc 2).pow 2)).log hne))).prodMk
    (contDiffAt_const.add ((Real.contDiff_arctan.contDiffAt.comp q (hX.div (hc 2) hq.ne')).div_const
      π))

/-- Near the plane the inverse stretch is the height of the unit circle. -/
lemma hasDerivAt_inv_verticalStretch {z : ℝ} (hz : |z| < 1 / 4) :
    HasDerivAt (fun s => (verticalStretch s)⁻¹) (-z / √(1 - z ^ 2)) z := by
  have h1 : 0 < 1 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  have e : (fun s => (verticalStretch s)⁻¹) =ᶠ[𝓝 z] fun s => √(1 - s ^ 2) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz] with s hs
    rw [verticalStretch, inv_inv, heightCutoff_of_le (by nlinarith [sq_abs s, abs_nonneg s])]
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  refine (((hasDerivAt_pow 2 z).const_sub 1).sqrt h1.ne').congr_deriv ?_
  rw [Nat.cast_ofNat]
  ring

/-- The upward derivative of the stretched coordinates near the plane. -/
lemma hasDerivAt_stretchedCoord {q : E} (hq : 0 < q 2) (hq4 : q 2 < 1 / 4) {X ν : ℝ}
    (hXq : X = √(1 - q 2 ^ 2) * q 0) (hν : ν = -(q 2 / (1 - q 2 ^ 2))) :
    HasDerivAt (fun δ : ℝ => stretchedCoord (q + δ • EuclideanSpace.single 2 1))
      (((0, (ν * X ^ 2 + q 2) / (X ^ 2 + q 2 ^ 2)),
        X * (q 2 * ν - 1) / (π * (X ^ 2 + q 2 ^ 2))) : (ℝ × ℝ) × ℝ) 0 := by
  have h1 : 0 < 1 - q 2 ^ 2 := by nlinarith
  have hs := sqrt_pos.2 h1
  have hstr : (verticalStretch (q 2))⁻¹ = √(1 - q 2 ^ 2) := by
    rw [verticalStretch, inv_inv, heightCutoff_of_le (by nlinarith)]
  have hd : 0 < X ^ 2 + q 2 ^ 2 := by positivity
  have hz : HasDerivAt (fun δ : ℝ => q 2 + δ) 1 0 := (hasDerivAt_id _).const_add _
  have hX : HasDerivAt (fun δ : ℝ => (verticalStretch (q 2 + δ))⁻¹ * q 0) (ν * X) 0 := by
    have habs : |q 2 + 0| < 1 / 4 := by rwa [add_zero, abs_of_pos hq]
    refine (((hasDerivAt_inv_verticalStretch habs).comp 0 hz).mul_const (q 0)).congr_deriv ?_
    simp only [add_zero, hν, hXq]
    field_simp
    rw [sq_sqrt h1.le]
  have hX0 : (verticalStretch (q 2 + 0))⁻¹ * q 0 = X := by rw [add_zero, hstr, hXq]
  have hlog := (((hX.fun_pow 2).fun_add (hz.fun_pow 2)).log (by positivity)).const_mul (1 / 2)
  have hat := (((hX.fun_div hz (by simpa using hq.ne')).arctan).div_const π).const_add (1 / 2)
  have hall : HasFDerivAt _ _ (0 : ℝ) :=
    ((hasDerivAt_const (0 : ℝ) (q 1)).prodMk hlog).prodMk hat
  refine (hall.hasDerivAt.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun δ => ?_)
  · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      Prod.mk.injEq, true_and, hX0]
    constructor
    · simp only [add_zero, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_one]
      field_simp
    · simp only [add_zero, mul_one]
      have : 1 + (X / q 2) ^ 2 = (X ^ 2 + q 2 ^ 2) / q 2 ^ 2 := by
        field_simp
        ring
      rw [this]
      field_simp
  · simp [stretchedCoord]

/-- The differential of the coordinates in the upward direction. -/
lemma fderiv_handlebodyCoord_single {q : E} (hq : 0 < q 2) {v : (ℝ × ℝ) × ℝ}
    (hv : HasDerivAt (fun δ : ℝ => stretchedCoord (q + δ • EuclideanSpace.single 2 1)) v 0) :
    fderiv ℝ handlebodyCoord q (EuclideanSpace.single 2 1) =
      fderiv ℝ (shrinkSpace 0) (stretchedCoord q) v := by
  have hg := ((contDiffAt_stretchedCoord hq).differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun δ : ℝ => q + δ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 2 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add q
  have e := (hg.comp_hasDerivAt_of_eq 0 hl (by simp)).unique hv
  have hs : DifferentiableAt ℝ (shrinkSpace 0) (stretchedCoord q) :=
    ((contDiff_shrinkSpace.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
  unfold handlebodyCoord
  rw [show (fun x => shrinkSpace 0 (stretchedCoord x)) = shrinkSpace 0 ∘ stretchedCoord from rfl,
    fderiv_comp q hs ((contDiffAt_stretchedCoord hq).differentiableAt (by simp))]
  exact congrArg _ e

end Canon.PlatModel

namespace Canon.Skein.TwicePuncturedDisc.DiagonalLoop

open Closure (sn cn)
open PlatModel (handlebodyCoord stretchedCoord)

/-- The ellipse at height `ε` round the ends `(-1, -1)` and `(1, 1)`. -/
def diagonalPoint (ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[5 / 4 * cn t, 5 / 4 * cn t + 1 / 2 * sn t, ε]

/-- The loop in coordinates is the first stage. -/
theorem handlebodyCoord_diagonalPoint {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 4)) (t : ℝ) :
    handlebodyCoord (diagonalPoint ε t) = shrinkSpace 0 (firstCurve ε 0 t) ∧
      fderiv ℝ handlebodyCoord (diagonalPoint ε t) (EuclideanSpace.single 2 1) =
        fderiv ℝ (shrinkSpace 0) (firstCurve ε 0 t) (firstFraming ε 0 t) := by
  have hz : diagonalPoint ε t 2 = ε := by simp [diagonalPoint]
  have hstr : (PlatModel.verticalStretch ε)⁻¹ = √(1 - ε ^ 2) := by
    rw [PlatModel.verticalStretch, inv_inv,
      PlatModel.heightCutoff_of_le (by nlinarith [hε.1, hε.2])]
  have e : stretchedCoord (diagonalPoint ε t) = firstCurve ε 0 t := by
    simp [stretchedCoord, firstCurve, stagePt, firstW, firstHeight, startWidth, diagonalPoint, hstr]
    constructor <;> ring_nf
  refine ⟨congrArg (shrinkSpace 0) e, ?_⟩
  rw [PlatModel.fderiv_handlebodyCoord_single (hz ▸ hε.1)
    (PlatModel.hasDerivAt_stretchedCoord (hz ▸ hε.1) (hz ▸ hε.2) rfl rfl), e]
  congr 1
  simp [firstFraming, diagonalPoint, startWidth, startShear]
  constructor <;> ring_nf

end Canon.Skein.TwicePuncturedDisc.DiagonalLoop

end
