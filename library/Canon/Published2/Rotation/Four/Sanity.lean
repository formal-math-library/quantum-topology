/-
Tests for the splitting of the rotation group of four-space.
-/
import Canon.Published2.Rotation.Four
import Canon.Published2.Rotation.UnitQuaternion
import Canon.Published2.SphereFrames

/-!
# Tests for the splitting of the rotation group of four-space

* The rotation of `(x, g)` is the map `t + v ↦ (t + g v) x` of the quaternions `t + v` with
  imaginary part `v`.
* Its columns form an oriented frame of the 3-sphere at `x`.
* With the rotation of a unit quaternion `p` in the place of `g` it is the map `q ↦ p q p̄ x`.
* The splitting is not one of groups: the translations on the right compose in the other order.
-/

namespace Published2.Rotation.FourSanity

open Quaternion Matrix

/-- The rotation of `(x, g)` turns the imaginary part by `g` and multiplies by `x` on the right. -/
theorem mulVec_fourHomeomorph (x : Metric.sphere (0 : ℍ[ℝ]) 1)
    (g : specialOrthogonalGroup (Fin 3) ℝ) (t : ℝ) (v : Fin 3 → ℝ) :
    (equivTuple ℝ).symm ((fourHomeomorph (x, g)).1 *ᵥ Fin.cons t v) =
      ((t : ℍ[ℝ]) + imaginary (g.1 *ᵥ v)) * x := by
  change (equivTuple ℝ).symm ((mulRightMatrix x * extend g) *ᵥ Fin.cons t v) = _
  rw [← mulVec_mulVec, equivTuple_mulRightMatrix_mulVec, extend_mulVec]
  congr 1
  ext
  · exact (add_zero t).symm
  · exact (zero_add _).symm
  · exact (zero_add _).symm
  · exact (zero_add _).symm

/-- The columns of a rotation form an oriented frame of the 3-sphere, at the point of the pair. -/
theorem columns_mem (y : Metric.sphere (0 : ℍ[ℝ]) 1 × specialOrthogonalGroup (Fin 3) ℝ) :
    (fun c => WithLp.toLp 2 fun r => (fourHomeomorph y).1 r c) ∈ sphereFrames 3 := by
  have h := (mem_orthogonalGroup_iff' _ _).1 (fourHomeomorph y).2.1
  have hi (c d : Fin 4) : inner ℝ (WithLp.toLp 2 fun r => (fourHomeomorph y).1 r c)
      (WithLp.toLp 2 fun r => (fourHomeomorph y).1 r d) = (1 : Matrix (Fin 4) (Fin 4) ℝ) c d := by
    rw [← h]
    simp [mul_apply, PiLp.inner_apply, mul_comm]
  refine ⟨?_, fun i => (hi 0 i.succ).trans (one_apply_ne (Fin.succ_ne_zero i).symm), ?_⟩
  · have h0 := hi 0 0
    rw [real_inner_self_eq_norm_sq, one_apply_eq] at h0
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h0
  · rw [Module.Basis.det_apply]
    exact ((mem_specialOrthogonalGroup_iff.1 (fourHomeomorph y).2).2.symm ▸ one_pos :
      0 < (fourHomeomorph y).1.det)

/-- With the rotation of a unit quaternion `p` it is the map `q ↦ p q p̄ x`. -/
theorem mulVec_ofUnitQuaternion (x p : Metric.sphere (0 : ℍ[ℝ]) 1) (q : ℍ[ℝ]) :
    (equivTuple ℝ).symm ((fourHomeomorph (x, ofUnitQuaternion p)).1 *ᵥ equivTuple ℝ q) =
      p * q * star (p : ℍ[ℝ]) * x := by
  have hp : (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere p,
      one_mul, Quaternion.coe_one]
  have hq : q = (q.re : ℍ[ℝ]) + imaginary (coordinates q) := by
    ext <;> simp [coordinates]
  have h := mulVec_fourHomeomorph x (ofUnitQuaternion p) q.re (coordinates q)
  have hc : equivTuple ℝ q = Fin.cons q.re (coordinates q) := rfl
  rw [hc, h, show (ofUnitQuaternion p).1 = conjMatrix p from rfl, imaginary_conjMatrix_mulVec]
  conv_rhs => rw [hq]
  rw [mul_add, add_mul, add_mul, add_mul, ← Quaternion.coe_commutes, mul_assoc (q.re : ℍ[ℝ]), hp,
    mul_one]

/-- The splitting is not a homomorphism of groups. -/
theorem not_map_mul : ¬ ∀ a b : Metric.sphere (0 : ℍ[ℝ]) 1 × specialOrthogonalGroup (Fin 3) ℝ,
    fourHomeomorph (a * b) = fourHomeomorph a * fourHomeomorph b := fun H => by
  have hn {q : ℍ[ℝ]} (hq : normSq q = 1) : q ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := by
    rw [normSq_eq_norm_mul_self] at hq
    exact mem_sphere_zero_iff_norm.2 (by nlinarith [norm_nonneg q])
  let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hi : normSq i = 1 := by rw [normSq_def']; norm_num [i]
  have hj : normSq j = 1 := by rw [normSq_def']; norm_num [j]
  have h := congrFun (congrFun (congrArg Subtype.val (H (⟨i, hn hi⟩, 1) (⟨j, hn hj⟩, 1))) 3) 0
  change (mulRightMatrix (i * j) * extend (1 * 1)) 3 0 =
    ((mulRightMatrix i * extend 1) * (mulRightMatrix j * extend 1)) 3 0 at h
  rw [one_mul, extend_one, mul_one, mul_one, mul_one] at h
  have hk : (i * j).imK = 1 := by rw [imK_mul]; norm_num [i, j]
  have h' : (i * j).imK = -1 := by
    refine h.trans ?_
    simp [mulRightMatrix, mul_apply, Fin.sum_univ_four, i, j]
  norm_num [hk] at h'

end Published2.Rotation.FourSanity
