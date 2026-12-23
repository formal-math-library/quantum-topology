/-
Profiles of heights for the fusion of two balls.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Shift
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Profile

/-!
# Heights for the fusion of balls

Along the handle between two balls the heights run from `0` to `2`.  The height `raiseHeight`
keeps the part up to `3 / 4` and squeezes the part from `13 / 16` on linearly below `1`, and
`seamHeight` moreover lowers the latter to the seam at `37 / 64`, keeping the part up to
`223 / 400`.

## Main definitions

* `BordismPresentation.ModularFunctor.raiseHeight`, `lowerHeight`, `seamHeight`.

## Main results

* `BordismPresentation.ModularFunctor.seamHeight_of_ge`: from `7 / 4` on the heights are linear.
-/

open scoped ContDiff
open Set RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The heights up to `3 / 4`, then linearly with the slope `1 / 16` up to `1` at `2`. -/
def raiseHeight (t : ℝ) : ℝ :=
  t + smoothStep (3 / 4) (13 / 16) t * ((7 / 8 + 1 / 16 * t) - (0 + 1 * t))

theorem contDiff_raiseHeight : ContDiff ℝ ∞ raiseHeight :=
  contDiff_id.add ((contDiff_smoothStep _ _).mul
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).sub
      (contDiff_const.add (contDiff_const.mul contDiff_id))))

theorem raiseHeight_of_le {t : ℝ} (h : t ≤ 3 / 4) : raiseHeight t = t := by
  rw [raiseHeight, smoothStep_of_le (by norm_num) h, zero_mul, add_zero]

theorem raiseHeight_of_ge {t : ℝ} (h : 13 / 16 ≤ t) : raiseHeight t = 1 - (2 - t) / 16 := by
  rw [raiseHeight, smoothStep_of_ge (by norm_num) h]
  ring

theorem deriv_raiseHeight_pos (t : ℝ) : 0 < deriv raiseHeight t :=
  deriv_glue_pos (g := id) contDiff_id (fun y => by simp) (a := 0) (c := 3 / 4) (d := 13 / 16)
    (p := 0) (s := 1) (p' := 7 / 8) (s' := 1 / 16) one_pos (by norm_num) (by norm_num)
    (by norm_num) (fun y _ => by simp) (fun y hy => by linarith [hy.2]) t

theorem strictMono_raiseHeight : StrictMono raiseHeight :=
  strictMono_of_deriv_pos deriv_raiseHeight_pos

@[simp]
theorem raiseHeight_two : raiseHeight 2 = 1 := by
  rw [raiseHeight_of_ge (by norm_num)]
  norm_num

/-- The heights up to `223 / 400`, and from `63 / 64` on lowered by `27 / 64`. -/
def lowerHeight (t : ℝ) : ℝ :=
  27 / 64 * (shiftIso (223 / 400 * (64 / 27))
    (show (0 : ℝ) < (9 / 16 - 223 / 400) * (64 / 27) by norm_num)).symm (t * (64 / 27))

theorem contDiff_lowerHeight : ContDiff ℝ ∞ lowerHeight :=
  contDiff_const.mul ((contDiff_shiftIso_symm _).comp (contDiff_id.mul contDiff_const))

theorem strictMono_lowerHeight : StrictMono lowerHeight := fun _ _ h =>
  mul_lt_mul_of_pos_left
    ((shiftIso _ _).symm.strictMono (mul_lt_mul_of_pos_right h (by norm_num))) (by norm_num)

theorem lowerHeight_of_le {t : ℝ} (h : t ≤ 223 / 400) : lowerHeight t = t := by
  rw [lowerHeight, (OrderIso.symm_apply_eq _).2 (show t * (64 / 27) =
    shiftUp (223 / 400 * (64 / 27)) ((9 / 16 - 223 / 400) * (64 / 27)) (t * (64 / 27)) from
      (shiftUp_of_le (by norm_num) (mul_le_mul_of_nonneg_right h (by norm_num))).symm)]
  ring

theorem lowerHeight_of_ge {t : ℝ} (h : 63 / 64 ≤ t) : lowerHeight t = t - 27 / 64 := by
  rw [lowerHeight, (OrderIso.symm_apply_eq _).2 (show t * (64 / 27) =
    shiftUp (223 / 400 * (64 / 27)) ((9 / 16 - 223 / 400) * (64 / 27)) (t * (64 / 27) - 1) from by
      rw [shiftUp_of_ge (by norm_num) (by linarith)]
      ring)]
  ring

theorem deriv_lowerHeight_pos (t : ℝ) : 0 < deriv lowerHeight t := by
  have hm := strictMono_lowerHeight.monotone.deriv_nonneg (x := t)
  refine hm.lt_of_ne fun h => ?_
  have hd := (contDiff_lowerHeight.differentiable (by simp) t).hasDerivAt
  set w := (9 / 16 - 223 / 400 : ℝ) * (64 / 27)
  set l := (223 / 400 : ℝ) * (64 / 27)
  obtain ⟨d, -, hd'⟩ := exists_hasDerivAt_shiftUp (l := l) (w := w) (by norm_num [w])
    (lowerHeight t * (64 / 27))
  have he : (fun s => shiftUp l w (lowerHeight s * (64 / 27))) = fun s => s * (64 / 27) := by
    funext s
    show (shiftIso l (show 0 < w by norm_num [w])) (lowerHeight s * (64 / 27)) = _
    rw [lowerHeight, show ∀ x : ℝ, 27 / 64 * x * (64 / 27) = x from fun x => by ring,
      OrderIso.apply_symm_apply]
  have h1 := (hd'.comp t (hd.mul_const (64 / 27))).unique
    (he ▸ ((hasDerivAt_id t).mul_const (64 / 27)) :
      HasDerivAt (fun s => shiftUp l w (lowerHeight s * (64 / 27))) (1 * (64 / 27)) t)
  rw [← h] at h1
  norm_num at h1

/-- The heights up to `223 / 400`, reaching the seam `37 / 64` linearly at `2`. -/
def seamHeight (t : ℝ) : ℝ :=
  lowerHeight (raiseHeight t)

theorem contDiff_seamHeight : ContDiff ℝ ∞ seamHeight :=
  contDiff_lowerHeight.comp contDiff_raiseHeight

theorem strictMono_seamHeight : StrictMono seamHeight :=
  strictMono_lowerHeight.comp strictMono_raiseHeight

theorem deriv_seamHeight_pos (t : ℝ) : 0 < deriv seamHeight t := by
  rw [show seamHeight = lowerHeight ∘ raiseHeight from rfl,
    deriv_comp t (contDiff_lowerHeight.differentiable (by simp) _)
      (contDiff_raiseHeight.differentiable (by simp) t)]
  exact mul_pos (deriv_lowerHeight_pos _) (deriv_raiseHeight_pos t)

theorem seamHeight_of_le {t : ℝ} (h : t ≤ 223 / 400) : seamHeight t = t := by
  rw [seamHeight, raiseHeight_of_le (by linarith), lowerHeight_of_le h]

/-- From `7 / 4` on the heights are linear. -/
theorem seamHeight_of_ge {t : ℝ} (h : 7 / 4 ≤ t) : seamHeight t = 37 / 64 + (t - 2) / 16 := by
  rw [seamHeight, raiseHeight_of_ge (by linarith), lowerHeight_of_ge (by linarith)]
  ring

@[simp]
theorem seamHeight_two : seamHeight 2 = 37 / 64 := by
  rw [seamHeight_of_ge (by norm_num)]
  norm_num

end BordismPresentation.ModularFunctor

end
