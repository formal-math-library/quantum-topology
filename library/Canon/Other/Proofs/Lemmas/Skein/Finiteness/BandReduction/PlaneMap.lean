import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow

/-!
# Maps of space that are affine in the plane and keep the height

An orientation preserving affine map of the first two coordinates, extended by the identity in the
third, is a positive embedding of space that keeps the vertical vector.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space)

/-- The affine map of space that moves the origin to `c` and is linear in the plane with columns
`(a, a')` and `(b, b')`, the height unchanged. -/
def planeMap (c : ℝ × ℝ) (a b a' b' : ℝ) (p : Space) : Space :=
  !₂[c.1 + (a * p 0 + b * p 1), c.2 + (a' * p 0 + b' * p 1), p 2]

variable {c : ℝ × ℝ} {a b a' b' : ℝ}

@[simp] lemma planeMap_zero (p : Space) :
    planeMap c a b a' b' p 0 = c.1 + (a * p 0 + b * p 1) := rfl

@[simp] lemma planeMap_one (p : Space) :
    planeMap c a b a' b' p 1 = c.2 + (a' * p 0 + b' * p 1) := rfl

@[simp] lemma planeMap_two (p : Space) : planeMap c a b a' b' p 2 = p 2 := rfl

/-- The linear part of a plane map. -/
def planeLinear (h : a * b' - b * a' ≠ 0) : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[a * p 0 + b * p 1, a' * p 0 + b' * p 1, p 2]
      invFun := fun p => !₂[(b' * p 0 - b * p 1) / (a * b' - b * a'),
        (a * p 1 - a' * p 0) / (a * b' - b * a'), p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun p => by ext i; fin_cases i <;> simp <;> rw [div_eq_iff h] <;> ring
      right_inv := fun p => by
        ext i; fin_cases i <;> simp <;> rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h]
            <;> ring }

lemma planeMap_eq (h : a * b' - b * a' ≠ 0) :
    planeMap c a b a' b' = fun p => !₂[c.1, c.2, 0] + planeLinear h p :=
  funext fun p => by ext i; fin_cases i <;> simp [planeMap, planeLinear]

lemma isPositiveEmbedding_planeMap (h : 0 < a * b' - b * a') :
    IsPositiveEmbedding (standardOrientation 3) (planeMap c a b a' b') := by
  have hd : 0 < (Matrix.of fun i j : Fin 3 =>
      planeLinear h.ne' (EuclideanSpace.single j (1 : ℝ)) i).det := by
    rw [Matrix.det_fin_three]
    simp [planeLinear]
    linarith
  rw [planeMap_eq h.ne']
  exact ⟨((planeLinear h.ne').toHomeomorph.trans (Homeomorph.addLeft _)).isOpenEmbedding,
    (contDiff_const.add (planeLinear h.ne').contDiff).contMDiff, finrank_euclideanSpace_fin,
    Closure.isPositiveFrame_affine _ _ hd _⟩

lemma fderiv_planeMap_vertical (h : a * b' - b * a' ≠ 0) (p : Space) :
    fderiv ℝ (planeMap c a b a' b') p vertical = vertical := by
  rw [planeMap_eq h, fderiv_const_add, ContinuousLinearEquiv.fderiv]
  ext i
  fin_cases i <;> simp [planeLinear, vertical]

end Canon.Skein.Encircling

end
