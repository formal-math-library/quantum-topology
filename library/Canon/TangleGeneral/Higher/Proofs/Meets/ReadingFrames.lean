import Canon.TangleGeneral.Higher.Proofs.Birth.LabelStraight
import Canon.TangleGeneral.Higher.Proofs.Classes.Slope
import Canon.TangleGeneral.Higher.Proofs.Meets.Param
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Data

/-!
# The planes read at Morse points of a meet

At a Morse point of index `p + 1` allowed by the slopes of all matrices of a meet, the dual
vectors of the framing rows in the span of these rows are a dual framing of the recorded frame.
With unchanged coordinates among the matrices the frame is then onto the rows, so it is a frame
of the meet: the turns read at the new points of a meet start at such frames.  At the top index,
whose first framing row has no time, the same holds by the slope condition of the births.

## Main definitions

* `TangleGeneral.Higher.readingMeetRows p g D`: the slope rows of a frame.
* `TangleGeneral.Higher.rowDuals B`: the dual vectors of rows in their span.

## Main results

* `TangleGeneral.Higher.PairsPositively.isMeetDual`: dual framings from rows.
* `TangleGeneral.Higher.isOntoRows_of_isMeetDual`: frames with dual framings are onto the rows.
* `TangleGeneral.Higher.mem_meetFrames_of_isMorseSlope`, `mem_meetFrames_of_isFoldSlope`: **the
  recorded frames of a meet.**
-/

open Matrix CobordismGeneral
open CobordismGeneral.Generation (rowDir)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*} {p : Fin (n + 2)}

/-- The rows of the slope of a matrix in the coordinates of a frame. -/
def readingMeetRows (p : Fin (n + 2)) (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Matrix (Fin (rowCount p)) (Fin (n + 2)) ℝ :=
  (g * D.toLinearMap.toMatrix').submatrix (slopeRow p) id

/-- Their products are the slopes. -/
theorem readingMeetRows_mulVec (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) (u : Fin (n + 2) → ℝ)
    (a : Fin (rowCount p)) : (readingMeetRows p g D *ᵥ u) a = (g *ᵥ D u) (slopeRow p a) := by
  rw [show D u = D.toLinearMap.toMatrix' *ᵥ u from (LinearMap.toMatrix'_mulVec _ u).symm,
    mulVec_mulVec]
  rfl

/-- The pairing through the rows. -/
theorem meetPairing_eq (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) (z : Fin (rowCount p) → ℝ) :
    meetPairing p g D L z = readingMeetRows p g D *ᵥ L z ⬝ᵥ z := by
  simp only [meetPairing, dotProduct, readingMeetRows_mulVec]

/-- The dual vectors of independent rows in their span. -/
def rowDuals {d j : ℕ} (B : Matrix (Fin j) (Fin d) ℝ) : (Fin j → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Bᵀ * (B * Bᵀ)⁻¹))

/-- Their values. -/
theorem rowDuals_apply {d j : ℕ} (B : Matrix (Fin j) (Fin d) ℝ) (z : Fin j → ℝ) :
    rowDuals B z = (Bᵀ * (B * Bᵀ)⁻¹) *ᵥ z := by
  simp [rowDuals]

variable {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
  {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}

/-- **Rows pairing positively with all slopes give a dual framing**: their duals. -/
theorem PairsPositively.isMeetDual {B : Matrix (Fin (rowCount p)) (Fin (n + 2)) ℝ}
    (h : ∀ i, PairsPositively (readingMeetRows p (g i) D) B) : IsMeetDual p g D (rowDuals B) := by
  intro i z hz
  have hu := isUnit_det_mul_transpose (h i).isUnit_det
  have hne : (B * Bᵀ)⁻¹ *ᵥ z ≠ 0 := fun e ↦ hz (by
    have := congrArg ((B * Bᵀ) *ᵥ ·) e
    simpa [mulVec_mulVec, mul_nonsing_inv _ hu] using this)
  rw [meetPairing_eq, rowDuals_apply]
  have := h i _ hne
  rwa [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec, Matrix.mul_assoc,
    ← mulVec_mulVec] at this

/-- Rows which pair positively with all slopes, in the numbers of the rows, give a dual framing. -/
theorem exists_isMeetDual_of_pairsPositively {q : ℕ} (e : rowCount p = q)
    {B : Matrix (Fin q) (Fin (n + 2)) ℝ}
    (h : ∀ i, PairsPositively ((readingMeetRows p (g i) D).submatrix (Fin.cast e.symm) id) B) :
    ∃ L, IsMeetDual p g D L := by
  subst e
  exact ⟨_, PairsPositively.isMeetDual (B := B) fun i ↦ by simpa using h i⟩

/-- **A frame with a dual framing is onto the rows** when the coordinates are unchanged in one of
the slopes. -/
theorem isOntoRows_of_isMeetDual (hone : ∃ i, g i = 1)
    {L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} (hL : IsMeetDual p g D L) :
    IsOntoRows p D := by
  obtain ⟨i, hi⟩ := hone
  let M : (Fin (rowCount p) → ℝ) →ₗ[ℝ] (Fin (rowCount p) → ℝ) :=
    (Matrix.toLin' (readingMeetRows p (g i) D)).comp L.toLinearMap
  have hinj : Function.Injective M := (injective_iff_map_eq_zero M).2 fun z hz ↦ by
    by_contra hne
    have := hL i z hne
    rw [meetPairing_eq, show readingMeetRows p (g i) D *ᵥ L z = 0 from hz, zero_dotProduct] at this
    exact lt_irrefl _ this
  intro w
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 hinj fun a ↦ w (rowIndex p a)
  refine ⟨L z, fun b hb ↦ ?_⟩
  obtain ⟨a, rfl⟩ := exists_rowIndex_eq hb
  have e := congrFun hz a
  change (readingMeetRows p (g i) D *ᵥ L z) _ = _ at e
  rw [readingMeetRows_mulVec, hi, one_mulVec] at e
  rw [readRows_rowIndex, e]

/-- The slope of recorded vectors through the rows of their frame. -/
theorem slope_eq_readingMeetRows {J : CriticalData (n + 1 + 1) (FramedLabel (k + (n + 1)) (n + 1))}
    (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) (u : Fin (n + 2) → ℝ)
    (a : Fin (rowCount p)) :
    (slopeData g J).slope u (rowDir a) = (readingMeetRows p g (frameMap J.label.2) *ᵥ u) a := by
  have := rowCount_eq p
  have hd : (rowDir a : Fin (n + 2)) =
      Fin.castSucc ⟨n + 1 + a - rowCount p, by have := a.isLt; omega⟩ :=
    Fin.ext (by simp [Generation.val_rowDir])
  rw [readingMeetRows_mulVec]
  show frameMap (rowVectors g J.label.2) u (rowDir a) = _
  rw [frameMap_apply, hd, frameMap_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, rowVectors, Fin.snoc_castSucc, smul_eq_mul,
    mulVec_sum, mulVec_smul]
  exact Finset.sum_congr rfl fun b _ ↦ by rfl

/-- Regularity only sees the Hessian and the cubic term. -/
theorem criticalData_isRegular_congr {d : ℕ} {J J' : CriticalData d}
    (hh : J'.hessian = J.hessian) (hc : J'.cubic = J.cubic) (h : J.IsRegular) : J'.IsRegular := by
  have hM : J'.hessianMatrix = J.hessianMatrix := by simp only [CriticalData.hessianMatrix, hh]
  exact ⟨fun u w ↦ by rw [hh, hM]; exact h.hessian_eq u w, by rw [hM]; exact h.transpose_eq,
    fun t u ↦ by rw [hc]; exact h.cubic_smul t u⟩

/-- **The recorded frame at a Morse point of a meet is a frame of the meet.** -/
theorem mem_meetFrames_of_isMorseSlope (hp : (p : ℕ) ≤ n) (hone : ∃ i, g i = 1)
    {J : CriticalData (n + 1 + 1) (FramedLabel (k + (n + 1)) (n + 1))}
    (hJ : (slopeData (1 : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) J).IsRegular)
    (hm : (slopeData (1 : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) J).IsMorse
      ((p : ℕ) + 1))
    (hs : ∀ i, (slopeData (g i) J).IsMorseSlope ((p : ℕ) + 1)) :
    frameMap J.label.2 ∈ meetFrames p g := by
  set J₁ := slopeData (1 : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) J
  set B := Matrix.of (J₁.framingRows ((p : ℕ) + 1))
  have hq : rowCount p = (p : ℕ) + 1 := rowCount_of_le hp
  have hh : ∀ h, (slopeData h J).hessian = J.hessian := fun _ ↦ rfl
  have hc : ∀ h, (slopeData h J).cubic = J.cubic := fun _ ↦ rfl
  have hl : ∀ h, (slopeData h J).label = J.label.1 := fun _ ↦ rfl
  have key : ∀ i, PairsPositively
      ((readingMeetRows p (g i) (frameMap J.label.2)).submatrix (Fin.cast hq.symm) id) B := by
    intro i
    have e : (slopeData (g i) J).framingRows ((p : ℕ) + 1) = J₁.framingRows ((p : ℕ) + 1) :=
      funext fun r ↦ by
        simp only [CriticalData.framingRows, CriticalData.framingProjection,
          CriticalData.hessianMatrix, hh, hl, J₁]
    refine (congrArg (fun R ↦ PairsPositively _ (Matrix.of R)) e).mp
      (isAlignedForm_of_isMorseSlope
        (criticalData_isRegular_congr (J := J₁) ((hh _).trans (hh 1).symm)
          ((hc _).trans (hc 1).symm) hJ)
        (CriticalData.IsMorse.congr (J := J₁) ((hh _).trans (hh 1).symm)
          ((hl _).trans (hl 1).symm) hm) (Nat.succ_le_succ hp)
        (fun u a ↦ ((congrArg ((slopeData (g i) J).slope u) (Fin.ext (by
          simp [Generation.val_rowDir, hq]))).trans
            (slope_eq_readingMeetRows (g i) u (Fin.cast hq.symm a))).symm) (hs i)).2.2
  obtain ⟨L, hL⟩ := exists_isMeetDual_of_pairsPositively hq key
  exact ⟨isOntoRows_of_isMeetDual hone hL, L, hL⟩

/-- **The recorded frame at a Morse point of the top index of a meet is a frame of the meet**: its
directions on which the untimed framing row vanishes are framed dually to the others. -/
theorem mem_meetFrames_of_isFoldSlope (hone : ∃ i, g i = 1)
    {J : CriticalData (n + 1 + 1) (FramedLabel (k + (n + 1)) (n + 1))}
    (hJ : (slopeData (1 : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) J).IsRegular)
    (hm : (slopeData (1 : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) J).IsMorse (n + 2))
    (hs : ∀ i, (slopeData (g i) J).IsFoldSlope (n + 1)) :
    frameMap J.label.2 ∈ meetFrames (Fin.last (n + 1)) g := by
  have hh : ∀ h, (slopeData h J).hessian = J.hessian := fun _ ↦ rfl
  obtain ⟨_, M, hM, hneg, -, hlin⟩ := (CriticalData.isMorse_iff hJ).1 hm
  set B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Matrix.of fun r ↦ M *ᵥ J.label.1 r
  have hB : IsUnit B := Matrix.linearIndependent_rows_iff_isUnit.1 hlin
  have hMu : ∀ u, M *ᵥ u = u := fun u ↦ by
    refine sub_eq_zero.1 (Matrix.mulVec_injective_iff_isUnit.2 hB
      ((funext fun r ↦ ?_).trans (mulVec_zero B).symm))
    show (M *ᵥ J.label.1 r) ⬝ᵥ (M *ᵥ u - u) = 0
    rw [dotProduct_sub, hM.dotProduct_comm_mulVec, hM.dotProduct_comm_mulVec, mulVec_mulVec,
      hM.mul_self, sub_self]
  have hq : rowCount (Fin.last (n + 1)) = n + 1 := by simp [rowCount]
  let e : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
    { toFun := fun z ↦ Fin.cases 0 fun a ↦ z (Fin.cast hq.symm a)
      map_add' := fun z z' ↦ funext fun a ↦ by cases a using Fin.cases <;> simp
      map_smul' := fun c z ↦ funext fun a ↦ by cases a using Fin.cases <;> simp }
  let L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
    LinearMap.toContinuousLinearMap ((Matrix.toLin' B⁻¹).comp e)
  have hBL : ∀ z, B *ᵥ L z = e z := fun z ↦ by
    show B *ᵥ (B⁻¹ *ᵥ e z) = e z
    rw [mulVec_mulVec, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det B).1 hB), one_mulVec]
  have hL : IsMeetDual (Fin.last (n + 1)) g (frameMap J.label.2) L := fun i z hz ↦ by
    have hne : L z ≠ 0 := fun h0 ↦ hz <| funext fun a ↦ by
      have h := congrFun (hBL z) (Fin.cast hq a).succ
      rw [h0, mulVec_zero] at h
      exact h.symm.trans rfl
    have h0 : (M *ᵥ J.label.1 0) ⬝ᵥ L z = 0 := congrFun (hBL z) 0
    have ht : (slopeData (g i) J).IsTimed le_rfl M (L z) := fun r hr ↦ by
      obtain rfl : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      exact h0
    have hM' : (slopeData (g i) J).hessianMatrix =
        (slopeData (1 : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) J).hessianMatrix := by
      simp only [CriticalData.hessianMatrix, hh]
    have h := ((hs i) le_rfl n.succ_pos M (by rw [hM']; exact hM)).1 (L z) hne
      ((hJ.hessian_eq (L z) (L z)).trans_le (hneg _ (hMu _) hne).le) ht
    refine h.trans_eq ((Fin.sum_univ_succ _).trans ?_)
    rw [show M *ᵥ (slopeData (g i) J).label ((0 : Fin (n + 2)).castLE le_rfl) ⬝ᵥ L z = 0 from h0,
      mul_zero, zero_add]
    refine Fintype.sum_equiv (finCongr hq.symm) _ _ fun a ↦ ?_
    refine congrArg₂ (· * ·) ?_ (congrFun (hBL z) a.succ)
    rw [← readingMeetRows_mulVec, ← slope_eq_readingMeetRows]
    refine congrArg _ (Fin.ext ?_)
    simp [Generation.val_rowDir]
    omega
  exact ⟨isOntoRows_of_isMeetDual hone hL, L, hL⟩

end TangleGeneral.Higher

end
