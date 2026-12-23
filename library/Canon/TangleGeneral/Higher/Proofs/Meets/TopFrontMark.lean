import Canon.TangleGeneral.Higher.Proofs.Birth.TopFrameMem
import Canon.TangleGeneral.Higher.Proofs.Meets.TopZoomedEnd

/-!
# The marks at the inflections as marks at the end of their frames

At the top axis the moved marks at the points of the inflections read the planes as the magnified
frames of the data do: their covectors as the rows over the factors, their products as the standard
one and their weighted matrices as the slopes times the factors.  So they are marks at the ends of
these frames along the slopes of the values, as moves of marks to the end ask.

## Main results

* `TangleGeneral.Higher.IsTopFrameData.isEndMark`: **the marks are read as by the frames.**
-/

open Matrix HigherBord HigherTangle
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open CobordismGeneral.Generation (rowDir val_rowDir)
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart)

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k j l : ℕ} {ι : Type} [Fintype ι] {ax : Fin (k + (j + 1))}
  {A : ι → Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ} {p : Fin (j + 1 + 1)}
  {K : Fin (k + (j + 1 + 1)) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (j + 1 + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := j + 1 + 1)
    (pathStart (markProj π (Mark k (j + 1)))) K l}
  {b : ExtSimplex l → Mark k (j + 1)} {D : ExtSimplex l → BirthPoint k (j + 1)}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}

/-- **The marks at the inflections are read on the lifts as by the frames.** -/
theorem IsTopFrameData.isEndMark (h : IsTopFrameData ax A p σ b D g μ) (s : ExtSimplex l) :
    (topInflectionFrame ax A σ.toPBordSimplex D g μ).IsEndMark ax s.1 (topBirthSlopeAt ax D A) A
      (deriv (fun Y ↦ foldValue σ.toPBordSimplex (Y, s)) (foldInflection σ.toPBordSimplex s))
      (D s).topFactor (b s) := by
  set F := topInflectionFrame ax A σ.toPBordSimplex D g μ
  have hpos := (h.isTopAllowed s).posDef
  have hpl : ∀ {y}, F.plane s.1 y = y → (D s).plane *ᵥ y = y := fun {y} hy ↦
    (topInflectionFrame_plane ax A _ D g μ s y).symm.trans hy
  have hread : F.read s.1 = orthoRead ((D s).product ax le_rfl) :=
    congrArg (fun t ↦ orthoRead ((D t).product ax le_rfl)) (simplexPoint_val s)
  have hrows : F.rows s.1 = (D s).topRows ax :=
    congrArg (fun t ↦ (D t).topRows ax) (simplexPoint_val s)
  refine ⟨(D s).topFactor_pos, fun y hy c ↦ ?_, fun y y' hy hy' ↦ ?_, fun a y hy c ↦ ?_⟩
  · have hfix := h.isStraightFrame.rowProjection_read (p := Fin.last (j + 1)) (by simp)
      (lt_irrefl _) s hy
    rw [h.toIsInflectionData.covector_read hpos c (hpl hy), ← hread, ← hfix, hrows,
      dotProduct_mulVec, ← mulVec_transpose, transpose_rowProjection,
      (h.isTopAllowed s).rowProjection_covector, smul_dotProduct, smul_eq_mul, ← hrows, hfix]
    rfl
  · rw [hread]
    exact h.toIsInflectionData.product_read hpos (hpl hy) (hpl hy')
  · rw [hread, topBirthSlopeAt, simplexPoint_val, BirthPoint.topFactor_mul_topSlopeAt_mulVec,
      orthoLift_orthoRead hpos, planeMap_mulVec_of_plane (hpl hy),
      BirthPoint.weightedSlope_mulVec, h.weight_eq,
      show (rowDir c : Fin (j + 1 + 1)) = c.castSucc from Fin.ext (by simp [val_rowDir]),
      Fin.snoc_castSucc]

end TangleGeneral.Higher

end
