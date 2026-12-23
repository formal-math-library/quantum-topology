import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SpherePairWinding

/-!
# The coordinate of a direction on the great circle

The great circle in the plane `y = 0` meets the direction `(q, 0, 1)` in the point with
stereographic coordinate `slopePlace q = q / (1 + √(1 + q²))`, which increases with `q`.

## Main definitions

* `Canon.SpherePlane.slopePlace`

## Main results

* `Canon.SpherePlane.coe_axisPoint_slopePlace`, `Canon.SpherePlane.strictMono_slopePlace`
-/

noncomputable section

open Real

namespace Canon.SpherePlane

/-- The stereographic coordinate on the great circle of the direction with slope `q`. -/
def slopePlace (q : ℝ) : ℝ := q / (1 + √(1 + q ^ 2))

lemma sqrt_one_add_sq_pos (q : ℝ) : 0 < √(1 + q ^ 2) := sqrt_pos.2 (by positivity)

lemma sq_slopePlace (q : ℝ) :
    1 + slopePlace q ^ 2 = 2 * √(1 + q ^ 2) / (1 + √(1 + q ^ 2)) ∧
      1 - slopePlace q ^ 2 = 2 / (1 + √(1 + q ^ 2)) := by
  have hs := sqrt_one_add_sq_pos q
  have hr : √(1 + q ^ 2) ^ 2 = 1 + q ^ 2 := sq_sqrt (by positivity)
  constructor
  · rw [slopePlace]; field_simp; linear_combination -hr
  · rw [slopePlace]; field_simp; linear_combination hr

lemma hasDerivAt_slopePlace (q : ℝ) :
    HasDerivAt slopePlace (1 / (√(1 + q ^ 2) * (1 + √(1 + q ^ 2)))) q := by
  have hs := sqrt_one_add_sq_pos q
  have hr : √(1 + q ^ 2) ^ 2 = 1 + q ^ 2 := sq_sqrt (by positivity)
  have hd : HasDerivAt (fun q : ℝ => 1 + √(1 + q ^ 2)) (q / √(1 + q ^ 2)) q := by
    refine ((((hasDerivAt_id' q).fun_pow 2).const_add 1).sqrt (by positivity)).const_add 1
      |>.congr_deriv ?_
    field_simp
    ring
  refine ((hasDerivAt_id' q).fun_div hd (by positivity)).congr_deriv ?_
  field_simp
  linear_combination hr

lemma strictMono_slopePlace : StrictMono slopePlace :=
  strictMono_of_hasDerivAt_pos hasDerivAt_slopePlace fun q => by
    have := sqrt_one_add_sq_pos q
    positivity

lemma coe_axisPoint_slopePlace (q : ℝ) :
    (axisPoint (slopePlace q) : EuclideanSpace ℝ (Fin 3)) = (√(1 + q ^ 2))⁻¹ • !₂[q, 0, 1] := by
  have hs := sqrt_one_add_sq_pos q
  obtain ⟨h1, h2⟩ := sq_slopePlace q
  rw [coe_axisPoint]
  ext i
  fin_cases i <;> simp [h1, h2] <;> field_simp
  rw [slopePlace]
  field_simp

end Canon.SpherePlane

end
