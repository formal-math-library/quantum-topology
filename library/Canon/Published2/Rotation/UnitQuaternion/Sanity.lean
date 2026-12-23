/-
Tests for `Canon.Published2.Rotation.UnitQuaternion`: the rotations of the unit quaternions.
-/
import Canon.Lemmas.Links2.Rotation.UnitQuaternion
import Canon.Published2.Rotation.UnitQuaternion

/-!
# Tests for the rotations of the unit quaternions

* The map is a covering of the rotation group, onto, and two unit quaternions have the same rotation
  exactly when they are equal or opposite: a double covering.
* It is the conjugation of imaginary quaternions, so it keeps the imaginary part of `p`, the axis,
  and the trace gives the angle.
* Values: `k` turns by half a turn about the third axis, and `(1 + k) / √2` by a quarter of a turn
  that takes the first basis vector to the second.
-/

namespace Published2.Rotation.UnitQuaternionSanity

open scoped Quaternion

open Manifold3

/-- The map is continuous. -/
theorem continuous_ofUnitQuaternion : Continuous ofUnitQuaternion := by
  refine Continuous.subtype_mk (continuous_matrix fun r c => ?_) _
  have h : Continuous fun p : Metric.sphere (0 : ℍ[ℝ]) 1 =>
      (p : ℍ[ℝ]) * imaginary (Pi.single c 1) * star (p : ℍ[ℝ]) := by fun_prop
  fin_cases r
  · exact Quaternion.continuous_imI.comp h
  · exact Quaternion.continuous_imJ.comp h
  · exact Quaternion.continuous_imK.comp h

/-- The squares of the four coordinates of a unit quaternion add up to one. -/
theorem sum_sq (p : Metric.sphere (0 : ℍ[ℝ]) 1) :
    (p : ℍ[ℝ]).re ^ 2 + (p : ℍ[ℝ]).imI ^ 2 + (p : ℍ[ℝ]).imJ ^ 2 + (p : ℍ[ℝ]).imK ^ 2 = 1 := by
  rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, norm_eq_of_mem_sphere, one_mul]

/-- The unit quaternions modulo `{1, -1}`, the real projective space of dimension three, are
homeomorphic to the rotation group. -/
theorem exists_homeomorph :
    ∃ h : SphereQuotient Quaternion.signSubgroup ≃ₜ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ p, h (SphereQuotient.mk Quaternion.signSubgroup p) = ofUnitQuaternion p := by
  let f : SphereQuotient Quaternion.signSubgroup → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Quotient.lift ofUnitQuaternion fun _ _ h => ofUnitQuaternion_eq_iff.2
      (SphereQuotient.mk_signSubgroup_eq_mk_iff.1 (Quotient.sound h))
  have hf : Continuous f :=
    (SphereQuotient.isQuotientMap_mk _).continuous_iff.2 continuous_ofUnitQuaternion
  have hb : Function.Bijective f := by
    constructor
    · intro P Q h
      obtain ⟨p, rfl⟩ := SphereQuotient.mk_surjective _ P
      obtain ⟨q, rfl⟩ := SphereQuotient.mk_surjective _ Q
      exact SphereQuotient.mk_signSubgroup_eq_mk_iff.2 (ofUnitQuaternion_eq_iff.1 h)
    · intro M
      obtain ⟨p, rfl⟩ := ofUnitQuaternion_surjective M
      exact ⟨SphereQuotient.mk _ p, rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf, fun p => rfl⟩

/-- **A covering.** -/
theorem isCoveringMap : IsCoveringMap ofUnitQuaternion := by
  obtain ⟨h, hh⟩ := exists_homeomorph
  convert (SphereQuotient.isCoveringMap_mk Quaternion.signSubgroup).homeomorph_comp h using 1
  exact funext fun p => (hh p).symm

/-- **Two sheets.** Two unit quaternions have the same rotation exactly when they are equal or
opposite. -/
theorem eq_iff {p q : Metric.sphere (0 : ℍ[ℝ]) 1} :
    ofUnitQuaternion p = ofUnitQuaternion q ↔ q = p ∨ q = -p :=
  ofUnitQuaternion_eq_iff

/-- Every rotation is that of a unit quaternion. -/
theorem surjective : Function.Surjective ofUnitQuaternion :=
  ofUnitQuaternion_surjective

/-- **Conjugation.** The rotation of `p` carries the vector of an imaginary quaternion `q` to that
of `p q p̄`. -/
theorem mulVec_eq (p : Metric.sphere (0 : ℍ[ℝ]) 1) (x y z : ℝ) :
    (ofUnitQuaternion p).1.mulVec ![x, y, z] =
      let q := (p : ℍ[ℝ]) * ⟨0, x, y, z⟩ * star (p : ℍ[ℝ])
      ![q.imI, q.imJ, q.imK] := by
  have h := imaginary_conjMatrix_mulVec p ![x, y, z]
  exact (coordinates_imaginary _).symm.trans (congrArg coordinates h)

/-- **The axis.** The rotation of `p` keeps the vector of the imaginary part of `p`. -/
theorem mulVec_im (p : Metric.sphere (0 : ℍ[ℝ]) 1) :
    (ofUnitQuaternion p).1.mulVec ![(p : ℍ[ℝ]).imI, (p : ℍ[ℝ]).imJ, (p : ℍ[ℝ]).imK] =
      ![(p : ℍ[ℝ]).imI, (p : ℍ[ℝ]).imJ, (p : ℍ[ℝ]).imK] := by
  have h := sum_sq p
  refine imaginary_injective ((imaginary_conjMatrix_mulVec p _).trans ?_)
  ext <;> simp
  · ring
  · linear_combination (p : ℍ[ℝ]).imI * h
  · linear_combination (p : ℍ[ℝ]).imJ * h
  · linear_combination (p : ℍ[ℝ]).imK * h

/-- **The angle.** The trace is `4 t ^ 2 - 1` for the real part `t` of `p`: if `t = cos (θ / 2)`,
this is `1 + 2 cos θ`, the trace of a rotation by the angle `θ`. -/
theorem trace_eq (p : Metric.sphere (0 : ℍ[ℝ]) 1) :
    (ofUnitQuaternion p).1.trace = 4 * (p : ℍ[ℝ]).re ^ 2 - 1 := by
  have h := sum_sq p
  simp [Matrix.trace_fin_three, ofUnitQuaternion, conjMatrix, coordinates]
  linear_combination -h

/-- **A quarter of a turn.** The quaternion `(1 + k) / √2` turns the first basis vector to the
second one, and the second one to the opposite of the first. -/
theorem quarter_turn (p : Metric.sphere (0 : ℍ[ℝ]) 1) (hp : (p : ℍ[ℝ]) = ⟨√2⁻¹, 0, 0, √2⁻¹⟩) :
    (ofUnitQuaternion p).1 = !![0, -1, 0; 1, 0, 0; 0, 0, 1] := by
  have h : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [ofUnitQuaternion, conjMatrix, coordinates, hp, h] <;>
    norm_num

end Published2.Rotation.UnitQuaternionSanity
