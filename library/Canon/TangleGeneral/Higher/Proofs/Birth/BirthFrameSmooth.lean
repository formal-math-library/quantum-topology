import Canon.TangleGeneral.Higher.Proofs.Birth.BirthFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.ExtensionSmooth
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothProjection
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightAxisData

/-!
# The frame of smooth data at points is a frame of a straight move

Where the data at the points of the extended simplex vary smoothly and are allowed, all fields of
their frame are smooth formulas in them; only the negative projection is chosen, and it is smooth
as the form is positive off it.  So with smooth slopes allowing the forms the frame satisfies the
hypotheses of a straight move.  It depends at each parameter on the data there alone, and where a
slope reads the coordinates of the times the second derivative zero is allowed.

## Main definitions

* `TangleGeneral.Higher.BirthPoint.IsSmoothFamily D`: data varying smoothly.

## Main results

* `TangleGeneral.Higher.isStraightFrame_birthFrame`: **the hypotheses of a straight move.**
* `TangleGeneral.Higher.birthFrame_fixed_congr`: it depends on the data at the parameter alone.
* `TangleGeneral.Higher.birthFrame_lift_eq`: the slope reads the coordinates of the times.
* `TangleGeneral.Higher.mem_boundSet_zero_birthFrame`: **zero is allowed.**
-/

open Matrix Set HigherBord CobordismGeneral
open CobordismGeneral.Generation (rowDir)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l m : ℕ}

namespace BirthPoint

/-- **Data varying smoothly** over the extended simplex, in all entries. -/
structure IsSmoothFamily (D : ExtSimplex l → BirthPoint k n) : Prop where
  /-- The planes. -/
  plane : ∀ a b, ExtSimplex.IsSmooth fun s ↦ (D s).plane a b
  /-- The forms. -/
  form : ∀ a b, ExtSimplex.IsSmooth fun s ↦ (D s).form a b
  /-- The slopes. -/
  slope : ExtSimplex.IsSmooth fun s ↦ (D s).slope
  /-- The velocities. -/
  speed : ∀ a, ExtSimplex.IsSmooth fun s ↦ (D s).speed a
  /-- The covectors of the marks. -/
  covector : ∀ a b, ExtSimplex.IsSmooth fun s ↦ (D s).mark.1 a b
  /-- Their inner products. -/
  metric : ∀ a b, ExtSimplex.IsSmooth fun s ↦ (D s).mark.2.1.1 a b
  /-- Their weights. -/
  weight : ∀ r, ExtSimplex.IsSmooth fun s ↦ (D s).mark.2.2 r

namespace IsSmoothFamily

variable {ax : Fin (k + n)} {hi : i + 1 ≤ n} {D : ExtSimplex l → BirthPoint k n}
  (h : IsSmoothFamily D)
  (hdet : ∀ s, IsUnit (timedSelection hi * (D s).plane * (timedSelection hi)ᵀ).det)
  (hpos : ∀ s, ((D s).product ax hi).PosDef)
include h hdet

/-- The plane maps are smooth. -/
theorem contDiff_planeMap (a b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).planeMap hi a b :=
  contDiff_iff_contDiffAt.2 fun u ↦ by
    let S : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ := timedSelection hi
    let P := fun u ↦ (D (simplexPoint u)).plane
    have hP : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ P u a b) u := fun a b ↦
      (contDiff_comp_simplexPoint (h.plane a b)).contDiffAt
    have h₀ : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ (S * P u * Sᵀ) a b) u :=
      contDiffAt_mul_apply (contDiffAt_mul_apply (fun _ _ ↦ contDiffAt_const) hP)
        fun _ _ ↦ contDiffAt_const
    have h₁ : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ (S * P u * Sᵀ)⁻¹ a b) u :=
      contDiffAt_inv_apply h₀ (hdet (simplexPoint u))
    have h₂ : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ (P u * Sᵀ * (S * P u * Sᵀ)⁻¹ * S) a b) u :=
      contDiffAt_mul_apply (contDiffAt_mul_apply
        (contDiffAt_mul_apply hP fun _ _ ↦ contDiffAt_const) h₁) fun _ _ ↦ contDiffAt_const
    have h₃ : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ (1 - P u) a b) u := fun a b ↦
      contDiffAt_const.sub (hP a b)
    exact (hP a b).add (contDiffAt_mul_apply h₂ h₃ a b)

omit hdet in
/-- The lifts along the slopes are smooth. -/
theorem contDiff_slopeLift (r : Fin (k + (n + 1))) (c : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ slopeLift ax (D (simplexPoint u)).slope r c := by
  induction r using Fin.lastCases with
  | last =>
    by_cases hc : c = ax
    · simpa [slopeLift, hc] using contDiff_comp_simplexPoint h.slope
    · simpa [slopeLift, hc] using contDiff_const
  | cast r => simpa [slopeLift] using contDiff_const

/-- The products are smooth. -/
theorem contDiff_product (a b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).product ax hi a b :=
  contDiff_iff_contDiffAt.2 fun u ↦ by
    have hP : ∀ a b, ContDiffAt ℝ ∞ (fun u ↦ (D (simplexPoint u)).planeMap hi a b) u := fun a b ↦
      (h.contDiff_planeMap hdet a b).contDiffAt
    have hP' : ∀ a b, ContDiffAt ℝ ∞
        (fun u ↦ (1 - (D (simplexPoint u)).planeMap hi) a b) u := fun a b ↦
      contDiffAt_const.sub (hP a b)
    have hLP := contDiffAt_mul_apply
      (fun r c ↦ (h.contDiff_slopeLift (ax := ax) r c).contDiffAt (x := u)) hP
    exact (contDiffAt_mul_apply (contDiffAt_mul_apply (fun c d ↦ hLP d c) fun c d ↦
      (contDiff_comp_simplexPoint (h.metric c d)).contDiffAt) hLP a b).add
      (contDiffAt_mul_apply (fun c d ↦ hP' d c) hP' a b)

include hpos

/-- The orthonormal bases are smooth. -/
theorem contDiff_basis (a b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ orthoBasis ((D (simplexPoint u)).product ax hi) a b :=
  contDiff_orthoBasis (h.contDiff_product hdet) (fun u ↦ hpos (simplexPoint u)) a b

/-- The forms in the coordinates are smooth. -/
theorem contDiff_formRead (a b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).formRead ax hi a b :=
  contDiff_iff_contDiffAt.2 fun u ↦ by
    have hQ := fun a b ↦ (h.contDiff_basis hdet hpos a b).contDiffAt (x := u)
    have hP := fun a b ↦ (h.contDiff_planeMap hdet a b).contDiffAt (x := u)
    have hP' : ∀ a b, ContDiffAt ℝ ∞
        (fun u ↦ (1 - (D (simplexPoint u)).planeMap hi) a b) u := fun a b ↦
      contDiffAt_const.sub (hP a b)
    refine contDiffAt_mul_apply (contDiffAt_mul_apply (fun c d ↦ hQ d c) fun c d ↦ ?_) hQ a b
    simp only [Matrix.add_apply]
    exact (contDiffAt_mul_apply (contDiffAt_mul_apply (fun c d ↦ hP d c) fun c d ↦
      (contDiff_comp_simplexPoint (h.form c d)).contDiffAt) hP c d).add
      (contDiffAt_mul_apply (fun c d ↦ hP' d c) hP' c d)

/-- The covectors in the coordinates are smooth. -/
theorem contDiff_covectorRead (a : Fin (n + 1)) (b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).covectorRead ax hi a b := by
  simp only [BirthPoint.covectorRead, mulVec, dotProduct]
  exact ContDiff.sum fun r _ ↦ (contDiff_iff_contDiffAt.2 fun u ↦ contDiffAt_mul_apply
    (contDiffAt_mul_apply (fun r c ↦ (h.contDiff_slopeLift r c).contDiffAt)
      fun c d ↦ (h.contDiff_planeMap hdet c d).contDiffAt)
    (fun c d ↦ (h.contDiff_basis hdet hpos c d).contDiffAt) r b).mul
      (contDiff_comp_simplexPoint (h.covector a r))

/-- The axes are smooth. -/
theorem contDiff_axisRead (a : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).axisRead ax hi a :=
  (contDiff_apply ℝ ℝ a).comp ((contDiff_orthoRead (h.contDiff_product hdet)
    fun u ↦ hpos (simplexPoint u)).clm_apply
      (contDiff_pi.2 fun b ↦ contDiff_comp_simplexPoint (h.speed b)))

omit hdet hpos

/-- **The negative parts are smooth.** -/
theorem contDiff_negativePart (hall : ∀ s, (D s).IsAllowed ax hi) (a b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).negativePart ax hi a b :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_negativeProjection (fun c d ↦ (h.contDiff_formRead (fun s ↦ (hall s).isUnit_timed)
      (fun s ↦ (hall s).posDef) c d).contDiffAt)
      (hall _).isAligned.symm (Filter.Eventually.of_forall fun _ ↦ (hall _).isNegative)
      (hall _).isPositiveOff a b

/-- The rows are smooth. -/
theorem contDiff_rowsRead (hall : ∀ s, (D s).IsAllowed ax hi)
    (a : Fin (i + 1)) (b : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).rowsRead ax hi a b := by
  simp only [BirthPoint.rowsRead, Matrix.diagonal_mul, BirthPoint.factor]
  refine (Real.contDiff_exp.comp
    ((contDiff_comp_simplexPoint (h.weight _)).div_const 2)).mul ?_
  simp only [BirthPoint.baseRows, Matrix.of_apply, mulVec, dotProduct]
  exact ContDiff.sum fun c _ ↦
    (h.contDiff_negativePart hall b c).mul (h.contDiff_covectorRead
      (fun s ↦ (hall s).isUnit_timed) (fun s ↦ (hall s).posDef) _ c)

end IsSmoothFamily

end BirthPoint

variable {ι : Type*} [Fintype ι] {ax : Fin (k + n)} {hi : i + 1 ≤ n}
  {D : ExtSimplex l → BirthPoint k n}
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ} {g : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **The frame satisfies the hypotheses of a straight move** for slopes which rise along the axes
and allow the forms. -/
theorem isStraightFrame_birthFrame (hD : BirthPoint.IsSmoothFamily D)
    (hall : ∀ s, (D s).IsAllowed ax hi) (hR : ∀ a b r, ContDiff ℝ ∞ fun u ↦ R u a b r)
    (hrise : ∀ u a, 0 < (R u a *ᵥ (D (simplexPoint u)).axisRead ax hi) (Fin.last i))
    (hform : ∀ u a, IsSlopeForm (R u a) ((D (simplexPoint u)).rowsRead ax hi)
      ((D (simplexPoint u)).formRead ax hi))
    (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g)
    (hinf : ∀ u, ∃ x₀, IsInflectedProfile (fun X ↦ g (X, u)) x₀) :
    IsStraightFrame R (birthFrame ax hi D R c g) :=
  isStraightFrame_withChoices hc
    { contDiff := contDiff_toContinuousLinearMap_mulVecLin fun a b ↦
        contDiff_comp_simplexPoint (hD.plane a b)
      idem := fun s y ↦ by
        show (D (simplexPoint s.1)).plane *ᵥ ((D (simplexPoint s.1)).plane *ᵥ y) = _
        rw [mulVec_mulVec, (hall _).idem]
        rfl
      finrank_range := fun s ↦ (hall (simplexPoint s.1)).finrank_range }
    (contDiff_orthoRead (hD.contDiff_product fun s ↦ (hall s).isUnit_timed)
      fun u ↦ (hall (simplexPoint u)).posDef)
    (fun u ↦ orthoRead_orthoLift (hall (simplexPoint u)).posDef)
    (fun u ↦ orthoLift_orthoRead (hall (simplexPoint u)).posDef)
    (hD.contDiff_rowsRead hall)
    (hD.contDiff_axisRead (fun s ↦ (hall s).isUnit_timed) fun s ↦ (hall s).posDef)
    (hD.contDiff_formRead (fun s ↦ (hall s).isUnit_timed) fun s ↦ (hall s).posDef) hg hR
    (fun s ↦ (hall (simplexPoint s.1)).plane_rows) (fun u ↦ (hall (simplexPoint u)).isUnit_det)
    (fun u ↦ (hall (simplexPoint u)).axis_span) (fun u ↦ (hall (simplexPoint u)).axis_dual) hrise
    (fun u ↦ (hall (simplexPoint u)).isAligned) hform hinf

/-- **It depends at each parameter on the data, slopes, centres and profiles there alone.** -/
theorem birthFrame_fixed_congr {D' : ExtSimplex m → BirthPoint k n}
    {R' : (Fin (m + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {c' : (Fin (m + 1) → ℝ) → Fin (k + n) → ℝ} {g' : ℝ × (Fin (m + 1) → ℝ) → ℝ}
    {u : Fin (l + 1) → ℝ} {u' : Fin (m + 1) → ℝ} (hD : D (simplexPoint u) = D' (simplexPoint u'))
    (hR : R u = R' u') (hc : c u = c' u') (hg : ∀ X, g (X, u) = g' (X, u')) :
    (birthFrame ax hi D R c g).fixed u = (birthFrame ax hi D' R' c' g').fixed u' := by
  simp only [birthFrame, StraightFrame.withChoices_fixed, hR]
  simp only [StraightFrame.fixed, hD, hc, hg]

variable {s : ExtSimplex l} {a₀ : ι} (ha : R s.1 a₀ = (D s).slopeRead ax hi)
include ha

/-- A slope which reads the coordinates of the times reads those of the vectors. -/
theorem birthFrame_lift_eq (a : Fin (i + 1)) {r : Fin (k + n)} (hr : (r : ℕ) = k + n + a - (i + 1))
    (x : Fin (k + n) → ℝ) : (R s.1 a₀ *ᵥ x) a = (birthFrame ax hi D R c g).lift s.1 x r := by
  rw [ha, slopeRead_mulVec]
  show _ = orthoLift ((D (simplexPoint s.1)).product ax hi) x r
  rw [simplexPoint_val]
  exact congrArg _ (Fin.ext (by simp only [hr]; omega))

/-- **Zero is allowed** where the slopes with a time are those of matrices after the weights. -/
theorem mem_boundSet_zero_birthFrame (hall : (D s).IsAllowed ax hi)
    (hF : IsStraightFrame R (birthFrame ax hi D R c g)) (hax : (ax : ℕ) + 1 = k + n)
    {M : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hslope : ∀ a x (b : Fin (i + 1)), i + 1 ≤ n + (b : ℕ) →
      (D s).plane *ᵥ orthoLift ((D s).product ax hi) x = orthoLift ((D s).product ax hi) x →
      (D s).factor hi b * (R s.1 a *ᵥ x) b = (Fin.snoc (fun c : Fin n ↦ (M a *ᵥ fun r ↦
        Real.exp ((D s).mark.2.2 r.castSucc / 2) * orthoLift ((D s).product ax hi) x r)
          (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ) (rowDir b)) :
    (s, 0) ∈ (birthFrame ax hi D R c g).boundSet ax M (fun s ↦ (D s).covectorRead ax hi)
      fun s ↦ (D s).mark.2.2 := by
  refine hF.mem_boundSet_zero (by omega) a₀
    (fun x ↦ (birthFrame_lift_eq ha (Fin.last i) (by simp only [Fin.val_last]; omega) x).symm)
    ((D s).factor_pos hi) (fun a ↦ ?_) fun a x b hb ↦ ?_
  · show rowProjection ((D (simplexPoint s.1)).rowsRead ax hi) *ᵥ _ = _ • (D _).rowsRead ax hi a
    rw [simplexPoint_val]
    exact hall.rowProjection_covector a
  · show (D (simplexPoint s.1)).plane *ᵥ orthoLift ((D (simplexPoint s.1)).product ax hi) x =
      orthoLift ((D (simplexPoint s.1)).product ax hi) x → _
    rw [simplexPoint_val]
    intro hx
    refine (hslope a x b hb hx).trans ?_
    show _ = (Fin.snoc (fun c : Fin n ↦ (M a *ᵥ fun r ↦ Real.exp ((D s).mark.2.2 r.castSucc / 2) *
      orthoLift ((D (simplexPoint s.1)).product ax hi) x r) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ) _
    rw [simplexPoint_val]

end TangleGeneral.Higher
