import Canon.TangleGeneral.Higher.Proofs.Birth.InflectionZoomReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.LegDualStart
import Canon.TangleGeneral.Higher.Proofs.Birth.RestartChoice

/-!
# The covectors at the start of the move of framings of a leg

At the normalised end of the straight move of data the weights are gone into the factors of the
rows.  So the covectors of the data, carried into the coordinates of the start, project to the rows
there, as do covectors which are these rows, and the projections at the start fix the planes.
These are what zero needs to be allowed on the straight way between these covectors.

## Main definitions

* `TangleGeneral.Higher.legStartCovectors`: **the covectors of the data at the start.**

## Main results

* `TangleGeneral.Higher.IsFrameData.continuous_legStartCovectors`,
  `TangleGeneral.Higher.legStartCovectors_congr`: they are continuous and natural.
* `TangleGeneral.Higher.IsFrameData.rowProjection_legStartCovectors`,
  `legStartProjection_mulVec_of_plane`: **rows and planes.**
-/

open CategoryTheory Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l m : ℕ} {ι : Type} [Fintype ι] (ax : Fin (k + n)) (hi : i + 1 ≤ n)
  (A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)

section Definition

variable {K : Fin (k + (n + 1)) → ℕ} (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
  (D : ExtSimplex l → BirthPoint k n) (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (μ : ExtSimplex l → ℝ)

/-- **The covectors of the data in the coordinates of the start** of the move of framings. -/
def legStartCovectors : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ :=
  let F := inflectionFrame ax hi A σ D g μ
  F.zoomedCovectors (F.weightedNormalSize (dataWeights D)) fun t ↦ (D t).covectorRead ax hi

variable {σ D g μ} {σ' : PBordSimplex 0 (n + 1) (k + (n + 1)) K m}
  {D' : ExtSimplex m → BirthPoint k n} {g' : ℝ × (Fin (m + 1) → ℝ) → ℝ} {μ' : ExtSimplex m → ℝ}

/-- **They commute with maps of vertices.** -/
theorem legStartCovectors_congr {f : Fin (m + 1) → Fin (l + 1)}
    (hM : σ'.M = Total.map f ⁻¹' σ.M)
    (hI : ∀ s, (σ'.I (Fin.last (k + n))).a 0 s =
      (σ.I (Fin.last (k + n))).a 0 (ExtSimplex.map f s))
    {s : ExtSimplex m} (hD : D' s = D (ExtSimplex.map f s))
    (hg : ∀ X, g' (X, s.1) = g (X, (ExtSimplex.map f s).1))
    (hμ : μ' s = μ (ExtSimplex.map f s)) :
    legStartCovectors ax hi A σ' D' g' μ' s =
      legStartCovectors ax hi A σ D g μ (ExtSimplex.map f s) := by
  have ht : dataWeights D' s.1 = dataWeights D (ExtSimplex.map f s).1 := by
    simp only [dataWeights, simplexPoint_val, hD]
  have e : ∀ {o : ℕ} (F : StraightFrame k n i o) t (v : ExtSimplex o) (c : Fin (n + 1))
      (q : Fin (k + n) → ℝ), (F.scaledRead (F.weightedNormalSize t) v.1 *
        orthoBasis (F.startProduct (F.weightedNormalSize t) v.1))ᵀ *ᵥ q =
      ((F.fixed v.1).scaledRead ((F.fixed v.1).weightedNormalSize fun _ ↦ t v.1) 0 *
        orthoBasis ((F.fixed v.1).startProduct
          ((F.fixed v.1).weightedNormalSize fun _ ↦ t v.1) 0))ᵀ *ᵥ q :=
    fun _ _ _ _ _ ↦ rfl
  funext c
  simp only [legStartCovectors, StraightFrame.zoomedCovectors]
  rw [e _ _ s c, e _ _ (ExtSimplex.map f s) c, inflectionFrame_fixed_map ax hi A hM hI hD hg hμ,
    ht, hD]

end Definition

omit [Fintype ι] in
/-- The factors of the rows are those of the data. -/
theorem rowWeightFactor_dataWeights (D : ExtSimplex l → BirthPoint k n) (s : ExtSimplex l) :
    rowWeightFactor hi (dataWeights D s.1) = (D s).factor hi := by
  funext c
  simp only [rowWeightFactor, halfWeightFactor, BirthPoint.factor, dataWeights, simplexPoint_val]

namespace IsFrameData

variable {ax hi A} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {b : C(ExtSimplex l, Mark k n)} {D : ExtSimplex l → BirthPoint k n}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
  (h : IsFrameData ax hi A p σ b D g μ) (hn : 1 ≤ n)
  (hax : (ax : ℕ) + 1 = k + n) {a₀ : ι} (hA : A a₀ = 1)
include h hn

include hax hA in
/-- **They are continuous.** -/
theorem continuous_legStartCovectors :
    Continuous (legStartCovectors ax hi A σ.toPBordSimplex D g μ) := by
  have hF := h.isStraightFrame hn
  have ha := (hF.contDiff_normalisingShift_size (h.endAxis_ne_zero hn hax hA)
    (fun u ↦ (h.endNumbers_spec hn u).1) h.contDiff_dataWeights).2
  have hO := fun r c ↦ contDiff_orthoBasis (hF.contDiff_startProduct ha)
    (fun u ↦ hF.posDef_startProduct (h.legSize_pos hn) u) r c
  have hT : Continuous fun s : ExtSimplex l ↦
      let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
      F.scaledRead (F.weightedNormalSize (dataWeights D)) s.1 *
        orthoBasis (F.startProduct (F.weightedNormalSize (dataWeights D)) s.1) :=
    (continuous_pi fun r ↦ continuous_pi fun c ↦
      (hF.contDiff_scaledRead ha r c).continuous.comp continuous_subtype_val).matrix_mul
    (continuous_pi fun r ↦ continuous_pi fun c ↦ (hO r c).continuous.comp continuous_subtype_val)
  refine continuous_pi fun c ↦ hT.matrix_transpose.matrix_mulVec (continuous_pi fun r ↦ ?_)
  have hc := ((h.isSmoothFamily.contDiff_covectorRead (fun s ↦ (h.isAllowed s).isUnit_timed)
    (fun s ↦ (h.isAllowed s).posDef) c r).continuous).comp
      (continuous_subtype_val : Continuous fun s : ExtSimplex l ↦ s.1)
  exact (continuous_congr fun s ↦ by simp only [Function.comp_apply, simplexPoint_val]).1 hc

/-- The projections at the start fix the zoomed planes. -/
theorem legStartProjection_mulVec_of_plane (s : ExtSimplex l) {y : Fin (k + n) → ℝ}
    (hy : let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
      zoomedPlane (F.weightedNormalSize (dataWeights D)) F.plane s.1 y = y) :
    legStartProjection ax hi A σ.toPBordSimplex D g μ s.1 *ᵥ y = y := by
  set a := (inflectionFrame ax hi A σ.toPBordSimplex D g μ).weightedNormalSize (dataWeights D)
  have hfix := (zoomedPlane_eq_self_iff (h.legSize_pos hn) _ _).1 hy
  rw [inflectionFrame_plane ax hi A σ.toPBordSimplex D g μ s] at hfix
  have hd : diagonal (fun r : Fin (k + n) ↦ a s.1 r.castSucc) *ᵥ y =
      fun r ↦ a s.1 r.castSucc * y r := funext fun r ↦ mulVec_diagonal _ _ _
  rw [legStartProjection, StraightFrame.startProjection, ← mulVec_mulVec, ← mulVec_mulVec, hd,
    simplexPoint_val, planeMap_mulVec_of_plane hfix]
  funext r
  rw [mulVec_diagonal, Pi.inv_apply]
  exact inv_mul_cancel_left₀ (h.legSize_pos hn _ _).ne' _

variable {E : DualEnds k n i l} {s : ExtSimplex l}
  (hE : IsDualEnds (fun a ↦ (timedSelection hi : Matrix (Fin (i + 1)) _ ℝ) * A a) a₀ E)
  (hstart : let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    let a := F.weightedNormalSize (dataWeights D)
    E.startRows s.1 = F.startRows a (fun u ↦ rowWeightFactor hi (dataWeights D u)) s.1 ∧
      E.startProduct s.1 = F.startProduct a s.1)
include hE hstart

/-- **The covectors of the data project to the rows at the start.** -/
theorem rowProjection_legStartCovectors (c : Fin (i + 1)) :
    let G := E.fieldsAt (fun _ ↦ 0) (fun a ↦ timedSelection hi * A a) a₀
    rowProjection (G.readRows s.1) *ᵥ
        legStartCovectors ax hi A σ.toPBordSimplex D g μ s
          (c.castLE (Nat.succ_le_succ (Nat.le_of_succ_le hi))) =
      G.readRows s.1 c := by
  intro G
  set F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
  set a := F.weightedNormalSize (dataWeights D)
  obtain ⟨hrows, hproduct⟩ := hstart
  obtain ⟨hGrows, hGsplit⟩ := DualEnds.fieldsAt_zero_eq hE s.1
  set T := F.scaledRead a s.1 * orthoBasis (F.startProduct a s.1) with hT
  have hTT : T * Tᵀ = 1 := mul_eq_one_comm.1 (by
    rw [hT, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (F.scaledRead a s.1)ᵀ,
      ← Matrix.mul_assoc]
    exact transpose_orthoBasis_mul_mul
      ((h.isStraightFrame hn).posDef_startProduct (h.legSize_pos hn) s.1))
  have he : ∀ q, 0 < ((D s).factor hi)⁻¹ q := fun q ↦ inv_pos.2 ((D s).factor_pos hi q)
  have hread : G.readRows s.1 = diagonal ((D s).factor hi)⁻¹ * ((D s).rowsRead ax hi * T) := by
    rw [DualFields.readRows, hGrows, hGsplit.trans hproduct, hrows, StraightFrame.startRows,
      StraightFrame.dividedRows, hT, Matrix.mul_assoc, Matrix.mul_assoc,
      rowWeightFactor_dataWeights]
    exact congrArg (fun t ↦ _ * ((D t).rowsRead ax hi * _)) (simplexPoint_val s)
  have hP := rowProjection_mul_transpose (E := Tᵀ) (by rw [transpose_transpose]; exact hTT)
    ((D s).rowsRead ax hi)
  rw [transpose_transpose] at hP
  rw [hread, rowProjection_diagonal_mul he, hP, ← mulVec_mulVec, ← mulVec_mulVec]
  show Tᵀ *ᵥ (rowProjection _ *ᵥ (T *ᵥ (Tᵀ *ᵥ (D s).covectorRead ax hi _))) = _
  rw [mulVec_mulVec _ T, hTT, one_mulVec, (h.isAllowed s).rowProjection_covector c, mulVec_smul]
  funext r
  rw [diagonal_mul]
  show _ * (Tᵀ *ᵥ _) r = _
  simp only [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, Pi.inv_apply]
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun q _ ↦ mul_comm _ _)


omit h hn hstart in
/-- **Covectors which are rows at the start project to them.** -/
theorem rowProjection_startRows (c : Fin (i + 1)) :
    let G := E.fieldsAt (fun _ ↦ 0) (fun a ↦ timedSelection hi * A a) a₀
    rowProjection (G.readRows s.1) *ᵥ (E.startRows s.1 * orthoBasis (E.startProduct s.1)) c =
      G.readRows s.1 c := by
  intro G
  obtain ⟨hGrows, hGsplit⟩ := DualEnds.fieldsAt_zero_eq hE s.1
  rw [show E.startRows s.1 * orthoBasis (E.startProduct s.1) = G.readRows s.1 by
    rw [DualFields.readRows, hGrows, hGsplit]]
  have hu := ((hE.isDualFields_fieldsAt (fun _ ↦ (0 : ℝ)) contDiff_const).isUnit_det s.1)
  simpa [funext_iff, Matrix.row] using rowProjection_mulVec_transpose hu (Pi.single c 1)

end IsFrameData

end TangleGeneral.Higher

end
