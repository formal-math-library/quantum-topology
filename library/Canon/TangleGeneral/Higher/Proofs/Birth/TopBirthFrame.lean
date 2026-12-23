import Canon.TangleGeneral.Higher.Proofs.Birth.BirthSlopeAt
import Canon.TangleGeneral.Higher.Proofs.Birth.TopInflectionFrame

/-!
# The frame of a straight move at the top axis

At the top axis the rows are the covectors on the whole plane and the row without time of a slope
reads itself at a factor.  On the span of the rows the slopes are square matrices in the pairings,
so the factor is the closed one of their blocks with times: it is smooth and natural in the data,
and with it all slopes allow the forms.  So smooth data at the points of the extended simplex give
a frame of a straight move at the top axis too.

## Main definitions

* `TangleGeneral.Higher.BirthPoint.topPairing`, `topSlopeAt`: **the slopes at the factor.**
* `TangleGeneral.Higher.topBirthFrame`, `topBirthSlopeAt`: **the frame and its slopes.**

## Main results

* `TangleGeneral.Higher.BirthPoint.IsTopRestriction.topSlopeAt_spec`: **they allow the form.**
* `TangleGeneral.Higher.contDiff_topRows`, `contDiff_topBirthSlopeAt`: rows and slopes are smooth.
* `TangleGeneral.Higher.isStraightFrame_topBirthFrame`: **the hypotheses of a straight move.**
* `TangleGeneral.Higher.topBirthFrame_fixed_congr`: it depends on the data at the parameter alone.
* `TangleGeneral.Higher.topBirthFrame_lift_eq`: the timed rows of the unit matrix read coordinates.
* `TangleGeneral.Higher.mem_boundSet_zero_topBirthFrame`: **zero is allowed.**
-/

open Matrix Set HigherBord CobordismGeneral
open CobordismGeneral.Generation (rowDir val_rowDir)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k j l m : ℕ} {ι : Type*} [Fintype ι]

namespace BirthPoint

variable (D : BirthPoint k (j + 1)) (ax : Fin (k + (j + 1)))
  (g : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ)

omit [Fintype ι] in
/-- The pairings of the rows with times of slopes on the span of the rows. -/
def topPairing (a : ι) : Matrix (Fin (j + 2)) (Fin (j + 2)) ℝ :=
  D.topReadSlope ax (D.weightedSlope le_rfl (g a)) *
    ((D.topRows ax)ᵀ * (D.topRows ax * (D.topRows ax)ᵀ)⁻¹)

/-- **The slopes**, the row without time at the factor of the pairings. -/
def topSlopeAt (a : ι) : Matrix (Fin (j + 1 + 1)) (Fin (k + (j + 1))) ℝ :=
  D.topSlope ax (D.weightedSlope le_rfl (g a)) (timelessFactor (D.topPairing ax g))

variable {D ax g} {E : Matrix (Fin (k + (j + 1))) (Fin (j + 1 + 1)) ℝ}
  {B : Matrix (Fin (j + 1 + 1)) (Fin (j + 1 + 1)) ℝ} {v : Fin (j + 1 + 1) → ℝ}

omit [Fintype ι] in
/-- The rows with times read the part in the span alone. -/
theorem IsTopRestriction.topReadSlope_mul_rowProjection (h : D.IsTopRestriction ax E B v)
    (S : Matrix (Fin (j + 1)) (Fin (k + (j + 1))) ℝ) :
    D.topReadSlope ax S * rowProjection (D.topRows ax) = D.topReadSlope ax S := by
  set Q := orthoBasis (D.product ax le_rfl)
  set F := Qᵀ * D.product ax le_rfl * E
  have hF : Fᵀ * F = 1 := h.orthonormal_read
  set M := diagonal (D.factor le_rfl)⁻¹ * S * D.planeMap le_rfl * Q with hM
  have e : M * rowProjection (D.topRows ax) = M := by
    rw [h.topRows_eq, rowProjection_mul_transpose hF, rowProjection_diagonal_mul D.topFactor_pos,
      rowProjection_eq_one h.isUnit_rows, Matrix.mul_one, hM,
      Matrix.mul_assoc _ (D.planeMap le_rfl) Q,
      show D.planeMap le_rfl * Q = E * Fᵀ from h.planeMap_mul_orthoBasis,
      Matrix.mul_assoc _ (E * Fᵀ), Matrix.mul_assoc E, ← Matrix.mul_assoc Fᵀ F, hF,
      Matrix.one_mul]
  exact congrArg (fun N : Matrix (Fin (j + 1)) (Fin (k + (j + 1))) ℝ ↦ N.submatrix topIndex id) e

variable (h : D.IsTopRestriction ax E B v)
  (hS : ∀ a, (∀ x, x ≠ 0 → x ⬝ᵥ (Eᵀ * D.form * E) *ᵥ x ≤ 0 → (B *ᵥ x) 0 = 0 →
      0 < ∑ b : Fin (j + 1), ((D.weightedSlope le_rfl (g a) * E) *ᵥ x) b * (B *ᵥ x) b.succ) ∧
    0 < ((D.weightedSlope le_rfl (g a) * E) *ᵥ v) (Fin.last j))
include h hS

omit [Fintype ι] in
/-- The pairings are positive where the row without time vanishes. -/
theorem IsTopRestriction.topPairing_pos (a : ι) (z : Fin (j + 2) → ℝ) (hz : z ≠ 0)
    (hz₀ : z 0 = 0) : 0 < D.topPairing ax g a *ᵥ z ⬝ᵥ z := by
  have hall := h.isTopAllowed
  obtain ⟨⟨c, hc⟩, -⟩ := h.exists_topSlope (hS a).1 (hS a).2
  set R := D.topRows ax
  set u := (Rᵀ * (R * Rᵀ)⁻¹) *ᵥ z with hu
  have hRu : R *ᵥ u = z := by
    rw [hu, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hall.isUnit_det, one_mulVec]
  have hu0 : u ≠ 0 := fun e ↦ hz (by rw [← hRu, e, mulVec_zero])
  have hv0 : D.axisRead ax le_rfl ≠ 0 := fun e ↦ by simpa [e] using hall.axis_dual
  have hle := hall.isAligned.nonpos hall.axis_span hv0 (u := u) (by
    rw [rowProjection, ← mulVec_mulVec, hRu])
  have := (hc c le_rfl).pairing_pos_of_eq_zero hu0 hle (hRu.symm ▸ hz₀)
  rwa [hu, mulVec_mulVec, hRu] at this

/-- **At the factor the slopes allow the form and rise along the axis.** -/
theorem IsTopRestriction.topSlopeAt_spec (a : ι) :
    IsSlopeForm (D.topSlopeAt ax g a) (D.topRows ax) (D.formRead ax le_rfl) ∧
      0 < (D.topSlopeAt ax g a *ᵥ D.axisRead ax le_rfl) (Fin.last (j + 1)) := by
  refine ⟨fun u hu hle ↦ ?_, (h.exists_topSlope (hS a).1 (hS a).2).2 _⟩
  have hall := h.isTopAllowed
  set R := D.topRows ax
  set z := R *ᵥ u
  have hz : z ≠ 0 := fun e ↦ hle.not_gt (hall.isAligned.pos u e hu)
  have hT : D.topPairing ax g a *ᵥ z =
      D.topReadSlope ax (D.weightedSlope le_rfl (g a)) *ᵥ u := by
    rw [topPairing, mulVec_mulVec, Matrix.mul_assoc _ _ R, Matrix.mul_assoc Rᵀ,
      ← Matrix.mul_assoc Rᵀ,
      ← rowProjection, h.topReadSlope_mul_rowProjection]
  have hp := pairing_timelessFactor (T := D.topPairing ax g) (h.topPairing_pos hS) a z hz
  have e := updateRow_smul_mulVec_dotProduct (D.topPairing ax g a) 1 0
    (timelessFactor (D.topPairing ax g)) z
  rw [one_mulVec] at e
  rw [e, hT] at hp
  rw [topSlopeAt, topSlope, updateRow_smul_mulVec_dotProduct]
  exact hp

omit h hS

/-- The rows with times of the slopes read the vectors after the matrices, over the factors. -/
theorem topFactor_mul_topSlopeAt_mulVec (a : ι) (b : Fin (j + 1)) (x : Fin (k + (j + 1)) → ℝ) :
    D.topFactor b.succ * (D.topSlopeAt ax g a *ᵥ x) b.succ =
      (D.weightedSlope le_rfl (g a) *ᵥ
        (D.planeMap le_rfl *ᵥ orthoLift (D.product ax le_rfl) x)) b := by
  rw [topSlopeAt, topSlope, topReadSlope, mulVec, updateRow_ne (Fin.succ_ne_zero b), topFactor,
    topIndex_succ]
  show _ * ((diagonal (D.factor le_rfl)⁻¹ * D.weightedSlope le_rfl (g a) * D.planeMap le_rfl *
    orthoBasis (D.product ax le_rfl)) *ᵥ x) (topIndex b.succ) = _
  rw [topIndex_succ, ← factor_mul_slopeAt_mulVec, slopeAt]
  simp only [Matrix.mul_assoc]

end BirthPoint

/-- **The slopes at the points of the simplex.** -/
def topBirthSlopeAt (ax : Fin (k + (j + 1))) (D : ExtSimplex l → BirthPoint k (j + 1))
    (g : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ) (u : Fin (l + 1) → ℝ) (a : ι) :
    Matrix (Fin (j + 1 + 1)) (Fin (k + (j + 1))) ℝ :=
  (D (simplexPoint u)).topSlopeAt ax g a

/-- **The frame** with centres `c` and profiles `μ`, its end chosen for the slopes `R`. -/
def topBirthFrame (ax : Fin (k + (j + 1))) (D : ExtSimplex l → BirthPoint k (j + 1))
    (R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (j + 1 + 1)) (Fin (k + (j + 1))) ℝ)
    (c : (Fin (l + 1) → ℝ) → Fin (k + (j + 1)) → ℝ) (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ) :
    StraightFrame k (j + 1) (j + 1) l :=
  StraightFrame.withChoices (R := R)
    { centre := c
      plane := fun u ↦ LinearMap.toContinuousLinearMap (D (simplexPoint u)).plane.mulVecLin
      read := fun u ↦ orthoRead ((D (simplexPoint u)).product ax le_rfl)
      lift := fun u ↦ orthoLift ((D (simplexPoint u)).product ax le_rfl)
      rows := fun u ↦ (D (simplexPoint u)).topRows ax
      axis := fun u ↦ (D (simplexPoint u)).axisRead ax le_rfl
      form := fun u ↦ (D (simplexPoint u)).formRead ax le_rfl
      profile := μ
      model := μ
      scale := fun _ ↦ 1
      weight := fun _ ↦ 1 }

variable {ax : Fin (k + (j + 1))} {D : ExtSimplex l → BirthPoint k (j + 1)}
  {g : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ}
  {c : (Fin (l + 1) → ℝ) → Fin (k + (j + 1)) → ℝ} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **The rows at the top are smooth** at smooth data. -/
theorem contDiff_topRows (hD : BirthPoint.IsSmoothFamily D) (hall : ∀ s, (D s).IsTopAllowed ax)
    (a : Fin (j + 1 + 1)) (b : Fin (k + (j + 1))) :
    ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).topRows ax a b := by
  have hdet := fun s ↦ (hall s).isUnit_timed
  have hpos := fun s ↦ (hall s).posDef
  have hfac : ∀ b : Fin (j + 1), ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).factor le_rfl b :=
    fun b ↦ Real.contDiff_exp.comp ((contDiff_comp_simplexPoint (hD.weight _)).div_const 2)
  simp only [BirthPoint.topRows, BirthPoint.topFactor, Matrix.diagonal_mul, Matrix.of_apply,
    mulVec, dotProduct]
  refine (hfac _).mul (ContDiff.sum fun r _ ↦
    (contDiff_iff_contDiffAt.2 fun u ↦ ?_).mul (hD.contDiff_covectorRead hdet hpos a r))
  exact contDiffAt_mul_apply (contDiffAt_mul_apply (contDiffAt_mul_apply
    (fun c d ↦ (hD.contDiff_basis hdet hpos d c).contDiffAt)
    fun c d ↦ (hD.contDiff_product hdet c d).contDiffAt)
    fun c d ↦ (hD.contDiff_planeMap hdet c d).contDiffAt)
    (fun c d ↦ (hD.contDiff_basis hdet hpos c d).contDiffAt) b r

/-- **So are the slopes**, where the data restrict to top births allowed by them. -/
theorem contDiff_topBirthSlopeAt (hD : BirthPoint.IsSmoothFamily D)
    (hres : ∀ s, ∃ E B v, (D s).IsTopRestriction ax E B v ∧ ∀ a,
      (∀ x, x ≠ 0 → x ⬝ᵥ (Eᵀ * (D s).form * E) *ᵥ x ≤ 0 → (B *ᵥ x) 0 = 0 →
        0 < ∑ b : Fin (j + 1),
          (((D s).weightedSlope le_rfl (g a) * E) *ᵥ x) b * (B *ᵥ x) b.succ) ∧
      0 < (((D s).weightedSlope le_rfl (g a) * E) *ᵥ v) (Fin.last j))
    (a : ι) (b : Fin (j + 1 + 1)) (r : Fin (k + (j + 1))) :
    ContDiff ℝ ∞ fun u ↦ topBirthSlopeAt ax D g u a b r := by
  choose E B v h hS using hres
  have hall := fun s ↦ (h s).isTopAllowed
  have hdet := fun s ↦ (hall s).isUnit_timed
  have hpos := fun s ↦ (hall s).posDef
  have hfac : ∀ b : Fin (j + 1), ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).factor le_rfl b :=
    fun b ↦ Real.contDiff_exp.comp ((contDiff_comp_simplexPoint (hD.weight _)).div_const 2)
  have hrows := contDiff_topRows hD hall
  have hread : ∀ a b r, ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).topReadSlope ax
      ((D (simplexPoint u)).weightedSlope le_rfl (g a)) b r := fun a b r ↦ by
    simp only [BirthPoint.topReadSlope, submatrix_apply, id_eq, BirthPoint.weightedSlope]
    refine contDiff_iff_contDiffAt.2 fun u ↦ contDiffAt_mul_apply (contDiffAt_mul_apply
      (fun p q ↦ ?_) fun c d ↦ (hD.contDiff_planeMap hdet c d).contDiffAt)
      (fun c d ↦ (hD.contDiff_basis hdet hpos c d).contDiffAt) _ _
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.inv_apply]
    exact ((hfac p).contDiffAt.inv ((D _).factor_pos _ p).ne').mul (contDiffAt_const.mul
      (Real.contDiff_exp.comp ((contDiff_comp_simplexPoint (hD.weight _)).div_const 2)).contDiffAt)
  have hpairing : ∀ a b c, ContDiff ℝ ∞ fun u ↦ (D (simplexPoint u)).topPairing ax g a b c :=
    fun a b c ↦ contDiff_iff_contDiffAt.2 fun u ↦ by
      have hB := fun a b ↦ (hrows a b).contDiffAt (x := u)
      exact contDiffAt_mul_apply (fun p q ↦ (hread a p q).contDiffAt)
        (contDiffAt_mul_apply (fun p q ↦ hB q p) (contDiffAt_inv_apply
          (contDiffAt_mul_apply hB fun p q ↦ hB q p) (hall (simplexPoint u)).isUnit_det)) b c
  simp only [topBirthSlopeAt, BirthPoint.topSlopeAt, BirthPoint.topSlope]
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [updateRow_self, Pi.smul_apply, smul_eq_mul]
    exact (contDiff_iff_contDiffAt.2 fun u ↦ contDiffAt_timelessFactor
      (fun a b c ↦ (hpairing a b c).contDiffAt) ((h _).topPairing_pos (hS _))).mul (hrows 0 r)
  · simp only [updateRow_ne hb]
    exact hread a b r

/-- **The frame satisfies the hypotheses of a straight move**, where at every point the data
restrict along a frame of the plane to a top birth allowed by the slopes. -/
theorem isStraightFrame_topBirthFrame (hD : BirthPoint.IsSmoothFamily D)
    (hres : ∀ s, ∃ E B v, (D s).IsTopRestriction ax E B v ∧ ∀ a,
      (∀ x, x ≠ 0 → x ⬝ᵥ (Eᵀ * (D s).form * E) *ᵥ x ≤ 0 → (B *ᵥ x) 0 = 0 →
        0 < ∑ b : Fin (j + 1),
          (((D s).weightedSlope le_rfl (g a) * E) *ᵥ x) b * (B *ᵥ x) b.succ) ∧
      0 < (((D s).weightedSlope le_rfl (g a) * E) *ᵥ v) (Fin.last j))
    (hc : ContDiff ℝ ∞ c) (hμ : ContDiff ℝ ∞ μ)
    (hinf : ∀ u, ∃ x₀, IsInflectedProfile (fun X ↦ μ (X, u)) x₀) :
    IsStraightFrame (topBirthSlopeAt ax D g)
      (topBirthFrame ax D (topBirthSlopeAt ax D g) c μ) := by
  have hR := contDiff_topBirthSlopeAt hD hres
  choose E B v h hS using hres
  have hall := fun s ↦ (h s).isTopAllowed
  have hdet := fun s ↦ (hall s).isUnit_timed
  have hpos := fun s ↦ (hall s).posDef
  have hrows := contDiff_topRows hD hall
  exact isStraightFrame_withChoices hc
    { contDiff := contDiff_toContinuousLinearMap_mulVecLin fun a b ↦
        contDiff_comp_simplexPoint (hD.plane a b)
      idem := fun s y ↦ by
        show (D (simplexPoint s.1)).plane *ᵥ ((D (simplexPoint s.1)).plane *ᵥ y) = _
        rw [mulVec_mulVec, (hall _).idem]
        rfl
      finrank_range := fun s ↦ (hall (simplexPoint s.1)).finrank_range }
    (contDiff_orthoRead (hD.contDiff_product hdet) fun u ↦ hpos (simplexPoint u))
    (fun u ↦ orthoRead_orthoLift (hpos (simplexPoint u)))
    (fun u ↦ orthoLift_orthoRead (hpos (simplexPoint u)))
    hrows (hD.contDiff_axisRead hdet hpos) (hD.contDiff_formRead hdet hpos) hμ hR
    (fun s ↦ (hall (simplexPoint s.1)).plane_rows) (fun u ↦ (hall (simplexPoint u)).isUnit_det)
    (fun u ↦ (hall (simplexPoint u)).axis_span) (fun u ↦ (hall (simplexPoint u)).axis_dual)
    (fun u a ↦ ((h _).topSlopeAt_spec (hS _) a).2) (fun u ↦ (hall (simplexPoint u)).isAligned)
    (fun u a ↦ ((h _).topSlopeAt_spec (hS _) a).1) hinf

/-- **It depends at each parameter on the data, centres and profiles there alone.** -/
theorem topBirthFrame_fixed_congr {D' : ExtSimplex m → BirthPoint k (j + 1)}
    {c' : (Fin (m + 1) → ℝ) → Fin (k + (j + 1)) → ℝ} {μ' : ℝ × (Fin (m + 1) → ℝ) → ℝ}
    {u : Fin (l + 1) → ℝ} {u' : Fin (m + 1) → ℝ} (hD : D (simplexPoint u) = D' (simplexPoint u'))
    (hc : c u = c' u') (hμ : ∀ X, μ (X, u) = μ' (X, u')) :
    (topBirthFrame ax D (topBirthSlopeAt ax D g) c μ).fixed u =
      (topBirthFrame ax D' (topBirthSlopeAt ax D' g) c' μ').fixed u' := by
  have hR : topBirthSlopeAt ax D g u = topBirthSlopeAt ax D' g u' :=
    funext fun a ↦ by rw [topBirthSlopeAt, topBirthSlopeAt, hD]
  simp only [topBirthFrame, StraightFrame.withChoices_fixed, hR]
  simp only [StraightFrame.fixed, hD, hc, hμ]

/-- **The timed rows of the slope of the unit matrix read coordinates.** -/
theorem topBirthFrame_lift_eq {a₀ : ι} (hg : g a₀ = 1) {s : ExtSimplex l}
    (hall : (D s).IsTopAllowed ax) (a : Fin (j + 1 + 1)) {r : Fin (k + (j + 1))}
    (ha : j + 1 + 1 ≤ j + 1 + (a : ℕ)) (hr : (r : ℕ) = k + (j + 1) + a - (j + 1 + 1))
    (x : Fin (k + (j + 1)) → ℝ) :
    (topBirthSlopeAt ax D g s.1 a₀ *ᵥ x) a =
      (topBirthFrame ax D (topBirthSlopeAt ax D g) c μ).lift s.1 x r := by
  obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero (i := a) fun e ↦ by simp [e] at ha
  show _ = orthoLift ((D (simplexPoint s.1)).product ax le_rfl) x r
  rw [topBirthSlopeAt, simplexPoint_val]
  refine mul_left_cancel₀ ((D s).topFactor_pos b.succ).ne' ?_
  rw [BirthPoint.topFactor_mul_topSlopeAt_mulVec, hg, BirthPoint.weightedSlope_one,
    ← mulVec_mulVec, mulVec_diagonal, BirthPoint.topFactor, topIndex_succ, mulVec_mulVec,
    BirthPoint.timedSelection_mul_planeMap hall.isUnit_timed, timedSelection_mulVec]
  exact congrArg (fun r ↦ _ * orthoLift _ x r) (Fin.ext (by simp only [hr, Fin.val_succ]; omega))

/-- **Zero is allowed** for the matrices, the unit one among them. -/
theorem mem_boundSet_zero_topBirthFrame {a₀ : ι} (hg : g a₀ = 1) {s : ExtSimplex l}
    (hall : (D s).IsTopAllowed ax) (hax : (ax : ℕ) + 1 = k + (j + 1))
    (hF : IsStraightFrame (topBirthSlopeAt ax D g)
      (topBirthFrame ax D (topBirthSlopeAt ax D g) c μ)) :
    (s, 0) ∈ (topBirthFrame ax D (topBirthSlopeAt ax D g) c μ).boundSet ax g
      (fun s ↦ (D s).covectorRead ax le_rfl) fun s ↦ (D s).mark.2.2 := by
  refine hF.mem_boundSet_zero le_rfl a₀ (fun x ↦ (topBirthFrame_lift_eq hg hall (Fin.last (j + 1))
      (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last]; omega) x).symm)
    (D s).topFactor_pos (fun a ↦ ?_) fun a x b hb ↦ ?_
  · show rowProjection ((D (simplexPoint s.1)).topRows ax) *ᵥ _ = _ • (D _).topRows ax a
    rw [simplexPoint_val]
    exact hall.rowProjection_covector a
  · obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero (i := b) fun e ↦ by simp [e] at hb
    show (D (simplexPoint s.1)).plane *ᵥ orthoLift ((D (simplexPoint s.1)).product ax le_rfl) x =
      orthoLift ((D (simplexPoint s.1)).product ax le_rfl) x → _
    rw [simplexPoint_val, topBirthSlopeAt, simplexPoint_val]
    intro hx
    rw [BirthPoint.topFactor_mul_topSlopeAt_mulVec, planeMap_mulVec_of_plane hx,
      BirthPoint.weightedSlope_mulVec]
    show _ = (Fin.snoc (fun c : Fin (j + 1) ↦ (g a *ᵥ fun r ↦
      Real.exp ((D s).mark.2.2 r.castSucc / 2) *
        orthoLift ((D (simplexPoint s.1)).product ax le_rfl) x r) (Fin.natAdd k c)) 0 :
          Fin (j + 1 + 1) → ℝ) (rowDir b.succ)
    rw [simplexPoint_val]
    exact congrArg _ (Fin.ext (by simp only [val_rowDir, Fin.val_succ]; omega))

end TangleGeneral.Higher
