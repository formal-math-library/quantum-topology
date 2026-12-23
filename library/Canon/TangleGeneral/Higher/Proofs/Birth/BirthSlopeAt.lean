import Canon.TangleGeneral.Higher.Proofs.Birth.BirthFrameSmooth
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldFrame

/-!
# The slopes of matrices at a point of a birth

At a point of a birth the slope of a matrix reads the rows with times of the matrix after the
weights of the mark, applied to the vectors of the plane, over the factors of the rows.  That of
the identity reads coordinates alone.  Along a simplex of such points these are the slopes which
a straight frame is asked to allow.

## Main definitions

* `TangleGeneral.Higher.BirthPoint.weightedSlope`: the rows with times of a matrix after the
  weights.
* `TangleGeneral.Higher.BirthPoint.slopeAt`, `birthSlopeAt`: **the slopes of matrices.**

## Main results

* `TangleGeneral.Higher.BirthPoint.slopeAt_one`: that of the identity reads coordinates.
* `TangleGeneral.Higher.BirthPoint.factor_mul_slopeAt_mulVec_of_plane`: on the plane it reads the
  weighted vectors after the matrix.
* `TangleGeneral.Higher.BirthPoint.IsBirthRestriction.slopeAt_spec`, `slopeAt_foldBirthPoint`:
  **they allow the form and rise along the axis.**
* `TangleGeneral.Higher.contDiff_birthSlopeAt`, `isStraightFrame_birthSlopeAt`,
  `mem_boundSet_zero_birthSlopeAt`: **so they are the slopes of a straight move.**
-/

open Matrix CobordismGeneral HigherBord
open CobordismGeneral.Generation (rowDir val_rowDir)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

namespace BirthPoint

variable (D : BirthPoint k n) (ax : Fin (k + n)) (hi : i + 1 ≤ n)

/-- The rows with times of a matrix after the weights of the mark. -/
def weightedSlope (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  timedSelection hi * G * diagonal fun r : Fin (k + n) ↦ Real.exp (D.mark.2.2 r.castSucc / 2)

/-- **The slope of a matrix.** -/
def slopeAt (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  diagonal (D.factor hi)⁻¹ *
    (D.weightedSlope hi G * D.planeMap hi * orthoBasis (D.product ax hi))

variable {D ax hi}

/-- The weights on the rows with times are the factors. -/
theorem weightedSlope_one :
    D.weightedSlope hi 1 = diagonal (D.factor hi) * timedSelection hi := by
  ext b r
  rw [weightedSlope, Matrix.mul_one, mul_diagonal, diagonal_mul]
  simp only [timedSelection, submatrix_apply, id_eq, Matrix.one_apply]
  split_ifs with h
  · subst h
    rw [one_mul, mul_one, factor]
  · simp

/-- **The weighted rows are the recorded slopes**: the last coordinates of the weighted vector
after the matrix, in the directions of the rows. -/
theorem weightedSlope_mulVec (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (x : Fin (k + n) → ℝ)
    (b : Fin (i + 1)) : (D.weightedSlope hi G *ᵥ x) b = (Fin.snoc (fun c : Fin n ↦
      (G *ᵥ fun r ↦ Real.exp (D.mark.2.2 r.castSucc / 2) * x r) (Fin.natAdd k c)) 0 :
        Fin (n + 1) → ℝ) (rowDir b) := by
  have hrow : (rowDir b : Fin (n + 1)) =
      (⟨n + b - (i + 1), by omega⟩ : Fin n).castSucc := Fin.ext (val_rowDir b)
  rw [hrow, Fin.snoc_castSucc, weightedSlope, ← mulVec_mulVec, ← mulVec_mulVec,
    timedSelection_mulVec]
  congr 1
  · funext r
    exact mulVec_diagonal _ _ r
  · exact Fin.ext (by simp only [Fin.val_natAdd]; omega)

/-- The slope reads the vectors with given coordinates on the plane. -/
theorem factor_mul_slopeAt_mulVec (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (x : Fin (k + n) → ℝ) (b : Fin (i + 1)) : D.factor hi b * (D.slopeAt ax hi G *ᵥ x) b =
      (D.weightedSlope hi G *ᵥ (D.planeMap hi *ᵥ orthoLift (D.product ax hi) x)) b := by
  rw [slopeAt, ← mulVec_mulVec, mulVec_diagonal, Pi.inv_apply, ← mul_assoc,
    mul_inv_cancel₀ (D.factor_pos hi b).ne', one_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  rfl

/-- **On the plane it reads the weighted vectors after the matrix.** -/
theorem factor_mul_slopeAt_mulVec_of_plane (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    {x : Fin (k + n) → ℝ}
    (hx : D.plane *ᵥ orthoLift (D.product ax hi) x = orthoLift (D.product ax hi) x)
    (b : Fin (i + 1)) : D.factor hi b * (D.slopeAt ax hi G *ᵥ x) b = (Fin.snoc (fun c : Fin n ↦
      (G *ᵥ fun r ↦ Real.exp (D.mark.2.2 r.castSucc / 2) * orthoLift (D.product ax hi) x r)
        (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ) (rowDir b) := by
  rw [factor_mul_slopeAt_mulVec, planeMap_mulVec_of_plane hx, weightedSlope_mulVec]

/-- **The slope of the identity reads coordinates.** -/
theorem slopeAt_one (hdet : IsUnit (timedSelection hi * D.plane * (timedSelection hi)ᵀ).det) :
    D.slopeAt ax hi 1 = D.slopeRead ax hi := by
  rw [slopeAt, weightedSlope_one, Matrix.mul_assoc (diagonal _),
    timedSelection_mul_planeMap hdet, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, diagonal_mul_diagonal]
  simp [slopeRead, (D.factor_pos hi _).ne']

/-- **It allows the form and rises along the axis**, where along a frame of the plane the weighted
rows allow the restricted form and rise along its axis. -/
theorem IsBirthRestriction.slopeAt_spec {E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ}
    {B : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ} {v : Fin (n + 1) → ℝ}
    (h : D.IsBirthRestriction ax hi E B v) {G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    (hS : IsSlopeForm (D.weightedSlope hi G * E) B (Eᵀ * D.form * E))
    (hrise : 0 < ((D.weightedSlope hi G * E) *ᵥ v) (Fin.last i)) :
    IsSlopeForm (D.slopeAt ax hi G) (D.rowsRead ax hi) (D.formRead ax hi) ∧
      0 < (D.slopeAt ax hi G *ᵥ D.axisRead ax hi) (Fin.last i) := by
  have e : D.slopeAt ax hi G = diagonal (D.factor hi)⁻¹ * D.weightedSlope hi G * D.planeMap hi *
      orthoBasis (D.product ax hi) := by
    simp only [slopeAt, Matrix.mul_assoc]
  rw [e]
  exact h.slope_read hS hrise

end BirthPoint

/-- **The slopes of matrices at the points of the simplex.** -/
def birthSlopeAt {ι : Type*} (ax : Fin (k + n)) (hi : i + 1 ≤ n)
    (D : ExtSimplex l → BirthPoint k n) (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (u : Fin (l + 1) → ℝ) (a : ι) : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  (D (simplexPoint u)).slopeAt ax hi (g a)

variable {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a₀ : ι} {ax : Fin (k + n)}
  {hi : i + 1 ≤ n} {D : ExtSimplex l → BirthPoint k n}

/-- **That of the unit matrix reads coordinates.** -/
theorem birthSlopeAt_eq_slopeRead (hg : g a₀ = 1) {s : ExtSimplex l}
    (hD : (D s).IsAllowed ax hi) : birthSlopeAt ax hi D g s.1 a₀ = (D s).slopeRead ax hi := by
  rw [birthSlopeAt, simplexPoint_val, hg, BirthPoint.slopeAt_one hD.isUnit_timed]

/-- **The slopes are smooth** in the parameter. -/
theorem contDiff_birthSlopeAt (hD : BirthPoint.IsSmoothFamily D)
    (hall : ∀ s, (D s).IsAllowed ax hi) (a : ι) (b : Fin (i + 1)) (r : Fin (k + n)) :
    ContDiff ℝ ∞ fun u ↦ birthSlopeAt ax hi D g u a b r := by
  simp only [birthSlopeAt, BirthPoint.slopeAt, BirthPoint.weightedSlope, BirthPoint.factor,
    Matrix.diagonal_mul, Pi.inv_apply]
  refine ((Real.contDiff_exp.comp ((contDiff_comp_simplexPoint (hD.weight _)).div_const 2)).inv
    fun _ ↦ (Real.exp_pos _).ne').mul (contDiff_iff_contDiffAt.2 fun u ↦ ?_)
  refine contDiffAt_mul_apply (contDiffAt_mul_apply (fun b r ↦ ?_)
    fun c d ↦ (hD.contDiff_planeMap (fun s ↦ (hall s).isUnit_timed) c d).contDiffAt)
      (fun c d ↦ (hD.contDiff_basis (fun s ↦ (hall s).isUnit_timed) (fun s ↦ (hall s).posDef)
        c d).contDiffAt) b r
  simp only [Matrix.mul_diagonal]
  exact contDiffAt_const.mul (Real.contDiff_exp.comp
    ((contDiff_comp_simplexPoint (hD.weight _)).div_const 2)).contDiffAt

/-- **At the inflection all the slopes allow the form and rise along the axis**, where the data of
the mark are of the class of the pairs of the matrices and the unit one is among them. -/
theorem slopeAt_foldBirthPoint {K : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}
    {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} (hn : 1 ≤ n) (hc : HasMemberCharts σ p)
    (hex : ∀ s, ∃ X, IsFoldInflection σ s X) (hg : g a₀ = 1) (hax : (ax : ℕ) + 1 = k + n)
    (hi : (p : ℕ) + 1 ≤ n) {μ : ExtSimplex l → Mark k n} {s : ExtSimplex l}
    (hclass : (((s, foldInflection σ s), 0), μ s) ∈ markValueSet p (IsPairClass g p) σ) (a : ι) :
    let D := foldBirthPoint p σ μ s
    IsSlopeForm (D.slopeAt ax hi (g a)) (D.rowsRead ax hi) (D.formRead ax hi) ∧
      0 < (D.slopeAt ax hi (g a) *ᵥ D.axisRead ax hi) (Fin.last (p : ℕ)) := by
  obtain ⟨E, B, v, h, hall⟩ :=
    exists_birthRestriction_foldBirthPoint hn hc hex hg hax hi hclass
  exact h.slopeAt_spec (hall a).1 (hall a).2

variable [Fintype ι] {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ}

/-- **The frame of allowed data is that of a straight move for these slopes**, where they allow
the forms and rise along the axes. -/
theorem isStraightFrame_birthSlopeAt (hD : BirthPoint.IsSmoothFamily D)
    (hall : ∀ s, (D s).IsAllowed ax hi)
    (hslope : ∀ s a, IsSlopeForm ((D s).slopeAt ax hi (g a)) ((D s).rowsRead ax hi)
      ((D s).formRead ax hi) ∧
        0 < ((D s).slopeAt ax hi (g a) *ᵥ (D s).axisRead ax hi) (Fin.last i))
    (hc : ContDiff ℝ ∞ c) (hμ : ContDiff ℝ ∞ μ)
    (hinf : ∀ u, ∃ x₀, IsInflectedProfile (fun X ↦ μ (X, u)) x₀) :
    IsStraightFrame (birthSlopeAt ax hi D g) (birthFrame ax hi D (birthSlopeAt ax hi D g) c μ) :=
  isStraightFrame_birthFrame hD hall (contDiff_birthSlopeAt hD hall)
    (fun u a ↦ (hslope (simplexPoint u) a).2) (fun u a ↦ (hslope (simplexPoint u) a).1) hc hμ hinf

/-- **Zero is allowed** for the matrices, the unit one among them. -/
theorem mem_boundSet_zero_birthSlopeAt (hg : g a₀ = 1) {s : ExtSimplex l}
    (hall : (D s).IsAllowed ax hi) (hax : (ax : ℕ) + 1 = k + n)
    (hF : IsStraightFrame (birthSlopeAt ax hi D g)
      (birthFrame ax hi D (birthSlopeAt ax hi D g) c μ)) :
    (s, 0) ∈ (birthFrame ax hi D (birthSlopeAt ax hi D g) c μ).boundSet ax g
      (fun s ↦ (D s).covectorRead ax hi) fun s ↦ (D s).mark.2.2 :=
  mem_boundSet_zero_birthFrame (birthSlopeAt_eq_slopeRead hg hall) hall hF hax fun a x b _ hx ↦ by
    rw [birthSlopeAt, simplexPoint_val]
    exact BirthPoint.factor_mul_slopeAt_mulVec_of_plane (g a) hx b

end TangleGeneral.Higher
