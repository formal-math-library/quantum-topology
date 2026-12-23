import Canon.Other.Proofs.TQFT.Extended.MooreBordism
import Canon.Other.Proofs.TQFT.Extended.Tagging
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Disjoint unions of signed point sets

The points of two summands are told apart by a new first coordinate of `ℓ²`, `0` on the first and
`1` on the second, their other coordinates being shifted by one.

## Main definitions

* `pointTags`: the two tags of `ℓ²`.
* `BordismPoints.empty`: the empty object.
* `BordismPoints.disjUnion`: disjoint union of objects.
-/

open Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace Canon

open SignedSubmanifold

/-- The unit vector of `ℓ²` in the first coordinate. -/
def firstAxis : BordismAmbient := lp.single 2 0 1

/-- The first coordinate of a point of `ℓ²`. -/
def firstCoord : BordismAmbient →L[ℝ] ℝ := innerSL ℝ firstAxis

/-- The first coordinate of the first unit vector is one. -/
theorem firstCoord_firstAxis : firstCoord firstAxis = 1 := by
  simp [firstCoord, firstAxis]

/-- The first coordinate of a multiple of the first unit vector. -/
theorem firstCoord_smul (a : ℝ) : firstCoord (a • firstAxis) = a := by
  simp [firstCoord_firstAxis]

/-- The unit vectors in the coordinates after the first are orthonormal. -/
theorem orthonormal_single_succ :
    Orthonormal ℝ fun i : ℕ => (lp.single 2 (i + 1) 1 : BordismAmbient) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j <;> simp [h]

/-- The shift of `ℓ²` by one coordinate to the right. -/
def shiftCoords : BordismAmbient →ₗᵢ[ℝ] BordismAmbient :=
  orthonormal_single_succ.orthogonalFamily.linearIsometry

/-- The shift of `ℓ²` by one coordinate to the left. -/
def unshiftCoords : BordismAmbient →L[ℝ] BordismAmbient :=
  ContinuousLinearMap.adjoint shiftCoords.toContinuousLinearMap

/-- Shifting left undoes shifting right. -/
theorem unshiftCoords_shiftCoords (v : BordismAmbient) : unshiftCoords (shiftCoords v) = v :=
  DFunLike.congr_fun shiftCoords.adjoint_comp_self v

/-- A shifted vector is orthogonal to the first unit vector. -/
theorem inner_firstAxis_shiftCoords (v : BordismAmbient) : ⟪firstAxis, shiftCoords v⟫_ℝ = 0 := by
  have h := (orthonormal_single_succ.orthogonalFamily.hasSum_linearIsometry v).mapL
    (innerSL ℝ firstAxis)
  refine h.unique ?_
  convert hasSum_zero with i
  rw [innerSL_apply_apply, LinearIsometry.toSpanSingleton_apply, inner_smul_right, firstAxis,
    lp.inner_single_left, lp.single_apply]
  simp

/-- A shifted vector has first coordinate zero. -/
theorem firstCoord_shiftCoords (v : BordismAmbient) : firstCoord (shiftCoords v) = 0 :=
  inner_firstAxis_shiftCoords v

/-- Shifting left kills the first unit vector. -/
theorem unshiftCoords_firstAxis : unshiftCoords firstAxis = 0 := by
  refine ext_inner_left ℝ fun v => ?_
  rw [unshiftCoords, ContinuousLinearMap.adjoint_inner_right, inner_zero_right, real_inner_comm]
  exact inner_firstAxis_shiftCoords v

/-- The tag by the number `b`: `v` goes to `b` followed by `v`. -/
def coordTag (b : ℝ) (U : Set ℝ) (hU : IsOpen U) (hb : b ∈ U) :
    Retractable BordismAmbient BordismAmbient where
  toFun v := b • firstAxis + shiftCoords v
  invFun := unshiftCoords
  source := univ
  target := firstCoord ⁻¹' U
  isOpen_source := isOpen_univ
  isOpen_target := hU.preimage firstCoord.continuous
  contDiffOn_toFun := (contDiff_const.add shiftCoords.toContinuousLinearMap.contDiff).contDiffOn
  contDiffOn_invFun := unshiftCoords.contDiff.contDiffOn
  map_source v _ := by
    show firstCoord (b • firstAxis + shiftCoords v) ∈ U
    simpa [firstCoord_firstAxis, firstCoord_shiftCoords] using hb
  left_inv v _ := by simp [unshiftCoords_firstAxis, unshiftCoords_shiftCoords]

/-- The value of a tag. -/
theorem coordTag_apply (b : ℝ) (U : Set ℝ) (hU : IsOpen U) (hb : b ∈ U) (v : BordismAmbient) :
    (coordTag b U hU hb).toFun v = b • firstAxis + shiftCoords v :=
  rfl

/-- The tags of two summands in `ℓ²`: a new first coordinate, `0` for the first and `1` for the
second.



-/
def pointTags : Tagging BordismAmbient BordismAmbient where
  left := coordTag 0 (Iio (1 / 2)) isOpen_Iio (mem_Iio.2 (by norm_num))
  right := coordTag 1 (Ioi (1 / 2)) isOpen_Ioi (mem_Ioi.2 (by norm_num))
  source_left := rfl
  source_right := rfl
  disjoint := disjoint_left.2 fun v (h : firstCoord v < 1 / 2) (h' : 1 / 2 < firstCoord v) =>
    lt_asymm h h'

variable {ε : Type*} [InvolutiveNeg ε] {X X' Y Y' Z Z' : BordismPoints ε}

namespace BordismPoints

/-- The empty object.

-/
def empty : BordismPoints ε where
  toSubmanifold :=
    { carrier := ∅
      HasSign := fun _ _ _ => False
      isSubmanifold := fun _ h => h.elim
      isTangentFrame := False.elim
      existsUnique_hasSign := fun h => h.1.elim
      hasSign_of_det_pos := fun h _ => h.elim
      hasSign_of_det_neg := fun h _ => h.elim
      eventually_hasSign := False.elim }
  isCompact := isCompact_empty

/-- The disjoint union of two objects: the first with a new coordinate `0` in front, the second
with `1`.



-/
def disjUnion (X Y : BordismPoints ε) : BordismPoints ε where
  toSubmanifold := pointTags.union X.toSubmanifold Y.toSubmanifold
  isCompact := by
    rw [← inter_univ (pointTags.union _ _).carrier]
    exact pointTags.isCompact_union_inter (by simpa using X.isCompact) (by simpa using Y.isCompact)

end BordismPoints

end Canon
