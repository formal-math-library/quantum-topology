import Canon.TangleGeneral.Higher.Proofs.Meets.Reading

/-!
# The turns and signs at the new points of the top index

At a Morse point of the top index all covectors of a mark are independent on the plane, so the
determinant of their values on the starting frame of the turn there is not zero.  Turns and this
determinant together are values at the new points, which tell apart the two signs of the untimed
covector.

## Main definitions

* `TangleGeneral.Higher.covectorDet`: the determinant of the covectors on the start of a turn.
* `TangleGeneral.Higher.signedTurnValue G₀`: the scaled turns with the determinants.

## Main results

* `TangleGeneral.Higher.covectorDet_ne_zero`: **it is not zero at new points of the top middle.**
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism CobordismGeneral HigherBord HigherTangle
  HigherCat
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap pathStart LabelledSimplex)
open TangleGeneral.FramedFunctions (HasDataAt)
open scoped Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The values of the covectors of a mark on the starting frame of a turn. -/
def startCovectors (w : Mark k n) (γ : CapTurn k n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a j ↦ w.1 a ⬝ᵥ (CapTurn.frames γ).1 0 (Pi.single j 1)

/-- **The determinant of the covectors on the start of a turn.** -/
def covectorDet : C(Mark k n × CapTurn k n, ℝ) :=
  ⟨fun q ↦ (startCovectors q.1 q.2).det, by
    refine Continuous.matrix_det (continuous_matrix fun a j ↦ ?_)
    simp only [startCovectors, Matrix.of_apply, dotProduct]
    refine continuous_finsetSum _ fun r _ ↦ Continuous.mul ?_ ?_
    · exact (continuous_apply r).comp ((continuous_apply a).comp continuous_fst.fst)
    · exact (continuous_apply r).comp (((continuous_subtype_val.comp
        (CapTurn.frames.continuous.comp continuous_snd)).eval continuous_const).clm_apply
          continuous_const)⟩

/-- Where a frame at the start reads the covectors by independent rows, it is not zero. -/
theorem covectorDet_ne_zero_of_linearIndependent {w : Mark k n} {γ : CapTurn k n}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hf : LinearIndependent ℝ fun i ↦ coordVector (k := k) (f i))
    (hmem : ∀ i, euclidVectorL (k + (n + 1)) (coordVector (f i)) ∈ (γ.1 0).toSubmoduleᗮ)
    (h : LinearIndependent ℝ (readLabels w f)) : covectorDet (w, γ) ≠ 0 := by
  obtain ⟨C, -, hC⟩ := γ.exists_frames_comp_eq hf hmem
  have e : Matrix.of (readLabels w f) = startCovectors w γ * C.toLinearMap.toMatrix' := by
    ext a i
    have hi := DFunLike.congr_fun hC (Pi.single i 1)
    simp [frameMap_apply, Finset.sum_ite_eq', Pi.single_apply] at hi
    simp only [Matrix.of_apply, readLabels, Matrix.mul_apply, startCovectors,
      LinearMap.toMatrix'_apply, ← hi]
    conv_lhs => rw [pi_eq_sum_univ' (C (Pi.single i 1)), map_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, dotProduct_smul, smul_eq_mul, mul_comm]
    rfl
  have hu : IsUnit (Matrix.of (readLabels w f)) := Matrix.linearIndependent_rows_iff_isUnit.1 h
  rw [Matrix.isUnit_iff_isUnit_det, e, Matrix.det_mul] at hu
  exact left_ne_zero_of_mul hu.ne_zero

variable (G₀ : MarkCondition k (n + 1) (Mark k n))

/-- The marks at the new points. -/
def newMarks : (newMarking (baseMap 0 k (n + 1)) G₀).PointValue (Mark k n) :=
  (pointLabelValue (M := newMarking (baseMap 0 k (n + 1)) G₀) fun _ _ _ h ↦ h.1.1).map
    ⟨fun w ↦ w.1.1.2, (continuous_fst.comp continuous_subtype_val).snd⟩

/-- **The scaled turns at the new points with the determinants of the covectors.** -/
def signedTurnValue : (newMarking (baseMap 0 k (n + 1)) G₀).PointValue (CapTurn k n × ℝ) :=
  (meetTurnValue G₀).pair (((newMarks G₀).pair (newTurnValue G₀)).map covectorDet)

variable {G₀}

/-- **The determinant is not zero at the new points of the middle of the top index.** -/
theorem covectorDet_ne_zero
    (h₀ : ∀ {U e w}, (filtrationCondition k n (n + 1)).Good U e w → G₀.Good U e w)
    {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj K).obj L)
    (x : (newMarking (baseMap 0 k (n + 1)) G₀).Point z)
    (hz : (markedSub (middleCondition k n (n + 1)) (baseMap 0 k (n + 1))).Mem z) :
    ((signedTurnValue G₀).value z x).2 ≠ 0 := by
  obtain ⟨⟨y, s⟩, hx⟩ := x
  let σ : LabelledSimplex (r := 0) (pathStart (markProj (baseMap 0 k (n + 1)) (Mark k n)))
    (fun i ↦ (K.unop i).len) L.unop.len := z
  set U := (simplexMembers σ s).base.union
  have he : ((0, y) : Canon.Bordism.Ambient (k + (n + 1))) ∈ U :=
    mem_union_simplexMembers σ hx.1.1
  have hlab := label_simplexMembers_of_mem σ he
  set lab := σ.label ⟨(toEuclid (k + (n + 1)) (0, y), s), (mem_union_stableTuple.1 he).2⟩
  have hnew : ¬ HasFrameData (CriticalData.IsInFiltration (n + 1)) U (0, y) lab.1.1.2 :=
    fun h ↦ hx.2 lab hlab (h₀ h)
  simp only [HasFrameData, HasDataAt, not_forall] at hnew
  obtain ⟨f, hf, c, hc, hcrit, hnot⟩ := hnew
  obtain ⟨_, P, hP⟩ :=
    CriticalData.IsBeforeBirths.isMorse_of_not (hz s _ _ hlab f hf c hc hcrit) hnot
  exact covectorDet_ne_zero_of_linearIndependent
    (linearIndependent_coordVector ⟨hf.linearIndependent, hf.eq_zero⟩)
    (euclidVectorL_coordVector_mem_start z ⟨(y, s), hx⟩ hc) (LinearIndependent.of_comp P hP.2.2)

end TangleGeneral.Higher
