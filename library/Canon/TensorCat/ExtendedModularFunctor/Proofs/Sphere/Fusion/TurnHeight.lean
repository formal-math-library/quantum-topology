/-
The height in the rectangle of a height of the straight part of the turned strand.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Band
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Heights

/-!
# Heights along the turned strand

Through the handle the strand over the place `1 / 4` of the right ball runs up to the height `2`.
The height `strandHeight H` is that of the rectangle whose point on the band has the height `H`,
raised; it decreases from above to `37 / 64` at `H = 2`.

## Main definitions

* `BordismPresentation.ModularFunctor.bandParamIso`: the parameter of the strand as an isomorphism
  of orders.
* `BordismPresentation.ModularFunctor.strandHeight`.
-/

open scoped ContDiff
open Set RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The parameter of the strand is onto. -/
theorem surjective_bandParam : Function.Surjective bandParam := fun y => by
  have hb : ∀ Z, 16 * (Z - 37 / 64) - 7 ≤ bandParam Z ∧
      bandParam Z ≤ 16 * (Z - 37 / 64) - 7 + 33 / 4 := fun Z => by
    have h0 := smoothStep_nonneg (75 / 128) (237 / 400) Z
    have h1 := smoothStep_le_one (75 / 128) (237 / 400) Z
    constructor <;> simp only [bandParam] <;> linarith
  obtain ⟨Z, -, hZ⟩ := intermediate_value_Icc
    (show (y + 7 - 33 / 4) / 16 + 37 / 64 ≤ (y + 7) / 16 + 37 / 64 by linarith)
    contDiff_bandParam.continuous.continuousOn
    (show y ∈ Icc (bandParam ((y + 7 - 33 / 4) / 16 + 37 / 64))
        (bandParam ((y + 7) / 16 + 37 / 64)) from
      ⟨by linarith [(hb ((y + 7 - 33 / 4) / 16 + 37 / 64)).2],
        by linarith [(hb ((y + 7) / 16 + 37 / 64)).1]⟩)
  exact ⟨Z, hZ⟩

/-- The parameter of the strand as an isomorphism of orders. -/
def bandParamIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ strictMono_bandParam surjective_bandParam

@[simp]
theorem bandParam_bandParamIso_symm (s : ℝ) : bandParam (bandParamIso.symm s) = s :=
  bandParamIso.apply_symm_apply s

/-- The height in the rectangle over the height `H` of the straight part. -/
def strandHeight (H : ℝ) : ℝ :=
  bandParamIso.symm (9 - 16 * raiseHeight H)

theorem contDiff_strandHeight : ContDiff ℝ ∞ strandHeight :=
  (bandParamIso.toHomeomorph.contDiff_symm_deriv (fun Z => (deriv_bandParam_pos Z).ne')
    (fun Z => (contDiff_bandParam.differentiable (by simp) Z).hasDerivAt) contDiff_bandParam).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_raiseHeight))

theorem strictAnti_strandHeight : StrictAnti strandHeight := fun _ _ h =>
  bandParamIso.symm.strictMono (by linarith [strictMono_raiseHeight h])

theorem bandParam_strandHeight (H : ℝ) : bandParam (strandHeight H) = 9 - 16 * raiseHeight H :=
  bandParam_bandParamIso_symm _

theorem strandHeight_two : strandHeight 2 = 37 / 64 := by
  refine strictMono_bandParam.injective ?_
  rw [bandParam_strandHeight, raiseHeight_two, bandParam_of_le (by norm_num)]
  norm_num

/-- Near the top of the handle the height is linear. -/
theorem strandHeight_of_ge {H : ℝ} (h : 15 / 8 ≤ H) : strandHeight H = 37 / 64 + (2 - H) / 16 := by
  refine strictMono_bandParam.injective ?_
  rw [bandParam_strandHeight, raiseHeight_of_ge (by linarith),
    bandParam_of_le (by linarith)]
  ring

theorem deriv_strandHeight_neg (H : ℝ) : deriv strandHeight H < 0 := by
  have h := (contDiff_bandParam.differentiable (by simp) (strandHeight H)).hasDerivAt.comp H
    (contDiff_strandHeight.differentiable (by simp) H).hasDerivAt
  rw [show bandParam ∘ strandHeight = fun s => 9 - 16 * raiseHeight s from
    funext bandParam_strandHeight] at h
  have he := h.unique
    (((contDiff_raiseHeight.differentiable (by simp) H).hasDerivAt.const_mul 16).const_sub 9)
  nlinarith [deriv_bandParam_pos (strandHeight H), deriv_raiseHeight_pos H]

end BordismPresentation.ModularFunctor

end
