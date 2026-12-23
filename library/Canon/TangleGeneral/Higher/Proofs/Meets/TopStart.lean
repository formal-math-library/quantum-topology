import Canon.TangleGeneral.Higher.Proofs.Meets.TopDuals

/-!
# Paths of frames with marks of the top index of a meet

A saddle at the top index of a meet is given by a path of frames and a mark which fits its start.
These data are an open condition on starting frame, covectors and weights, so families of them
deform to families with smooth starting frames, the marks kept.

## Main definitions

* `TangleGeneral.Higher.TopData g`: the paths of frames with marks.
* `TangleGeneral.Higher.topStart g`: their starting frames.
* `TangleGeneral.Higher.topDataSet g`: the families with smooth starting frames.

## Main results

* `TangleGeneral.Higher.isTopMark_iff_isMeetDual`: the marks through their dual framings.
* `TangleGeneral.Higher.isOpen_setOf_isTopMark`: **the condition is open.**
* `TangleGeneral.Higher.hasSmoothing_topStart`: **the starting frames smooth, keeping the marks.**
-/

open CategoryTheory Matrix Set HigherBord HigherCat HigherTangle
open TangleGeneral.Generation (smoothPart HasSmoothing)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- The values of the covectors as a product of matrices. -/
theorem covectorValues_eq_mul (w : Mark k n) (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    covectorValues w D = Matrix.of w.1 * D.toLinearMap.toMatrix' :=
  Matrix.ext fun a i ↦ by
    simp only [covectorValues, Matrix.of_apply, Matrix.mul_apply, LinearMap.toMatrix'_apply,
      dotProduct]
    rfl

/-- A mark fits a frame when the values are independent and their inverse is a dual framing. -/
theorem isTopMark_iff_isMeetDual {w : Mark k (n + 1)}
    {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ)} :
    IsTopMark g w D ↔ (covectorValues w D).det ≠ 0 ∧
      IsMeetDual (Fin.last (n + 1)) g (markFrame w D) (markDual w D) := by
  refine ⟨fun h ↦ ⟨h.det_ne_zero, h.isMeetDual⟩, fun ⟨hd, hdual⟩ ↦ ⟨hd, fun i u hu hu₀ ↦ ?_⟩⟩
  have hq : rowCount (Fin.last (n + 1)) = n + 1 := by simp [rowCount]
  set z : Fin (rowCount (Fin.last (n + 1))) → ℝ :=
    fun a ↦ (covectorValues w D *ᵥ u) (Fin.cast hq a).succ
  have hz : topLift z = covectorValues w D *ᵥ u := funext fun a ↦ by
    cases a using Fin.cases with
    | zero => exact hu₀.symm
    | succ a => simp [topLift, z]
  have hL : markDual w D z = u := by
    show (covectorValues w D)⁻¹ *ᵥ topLift z = u
    rw [hz, mulVec_mulVec, nonsing_inv_mul _ hd.isUnit, one_mulVec]
  refine (hdual i z fun h0 ↦ hu ?_).trans_eq ?_
  · rw [← hL, h0, map_zero]
  · rw [meetPairing, hL]
    refine Fintype.sum_equiv (finCongr hq) _ _ fun a ↦ congrArg₂ (· * ·)
      (congrArg _ (Fin.ext ?_)) rfl
    simp [slopeRow, rowCount]

variable (g) in
/-- **The data of saddles at the top index**: paths of frames and marks fitting their starts. -/
abbrev TopData : Type :=
  {q : CapFrames k (n + 1) × Mark k (n + 1) // IsTopMark g q.2 (q.1.1 0)}

variable (g) in
/-- **Their starting frames.** -/
def topStart : C(TopData g, (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :=
  startDir.comp ⟨fun q ↦ q.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- **The condition of the data is open** in starting frame, covectors and weights. -/
theorem isOpen_setOf_isTopMark [Finite ι] (G : InnerProduct (k + (n + 1 + 1))) :
    IsOpen {x : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) ×
        ((Fin (n + 2) → Fin (k + (n + 2)) → ℝ) × (Fin (k + (n + 2)) → ℝ)) |
      IsTopMark g (x.2.1, G, x.2.2) ((horizontalIncl k (n + 1)).comp x.1)} := by
  let X := ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) ×
    ((Fin (n + 2) → Fin (k + (n + 2)) → ℝ) × (Fin (k + (n + 2)) → ℝ))
  let w : X → Mark k (n + 1) := fun x ↦ (x.2.1, G, x.2.2)
  let D : X → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 2)) → ℝ) :=
    fun x ↦ (horizontalIncl k (n + 1)).comp x.1
  let J : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ) :=
    LinearMap.toContinuousLinearMap topLift
  let P : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (rowCount (Fin.last (n + 1))) → ℝ) :=
    ContinuousLinearMap.pi fun b ↦ ContinuousLinearMap.proj
      (Fin.succ (Fin.cast (by simp [rowCount]) b))
  have hPJ : ∀ z, P (J z) = z := fun z ↦ funext fun b ↦ by simp [P, J, topLift]
  have hD : Continuous D := continuous_const.clm_comp continuous_fst
  have hR : Continuous fun x ↦ covectorValues (w x) (D x) := continuous_matrix fun a i ↦ by
    have hβ : Continuous fun x : X ↦ x.2.1 a :=
      (continuous_apply a).comp (continuous_snd (X := _) (Y := _)).fst
    exact hβ.dotProduct (hD.clm_apply continuous_const)
  have hU : IsOpen {x | (covectorValues (w x) (D x)).det ≠ 0} :=
    isOpen_ne.preimage hR.matrix_det
  let M : X → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) := fun x ↦
    ((markFrame (w x) (D x)).comp (markDual (w x) (D x))).comp P
  have hM : ContinuousOn M {x | (covectorValues (w x) (D x)).det ≠ 0} := by
    intro x hx
    have hinv : ContinuousAt (fun x ↦ ((covectorValues (w x) (D x))⁻¹)ᵀ) x :=
      (continuous_id.matrix_transpose.continuousAt).comp ((continuousAt_matrix_inv _
        (NormedRing.inverse_continuousAt (Units.mk0 _ hx))).comp
          (f := fun x ↦ covectorValues (w x) (D x)) hR.continuousAt)
    have hL : ContinuousAt (fun x ↦ markDual (w x) (D x)) x := by
      refine ((continuous_topDual.continuousAt).comp hinv).congr
        (Filter.Eventually.of_forall fun y ↦ ?_)
      simp [topDual, markDual]
    have hW : Continuous fun x : X ↦ weightScale 1 x.2.2 :=
      continuous_clm_apply.2 fun v ↦ continuous_pi fun a ↦ by
        simp only [weightScale_apply]
        fun_prop
    have hF : Continuous fun x : X ↦ markFrame (w x) (D x) :=
      continuous_const.clm_comp (hW.clm_comp hD)
    exact ((hF.continuousAt.clm_comp hL).clm_comp continuousAt_const).continuousWithinAt
  have e : {x : X | IsTopMark g (w x) (D x)} = {x | (covectorValues (w x) (D x)).det ≠ 0} ∩
      M ⁻¹' {A | IsMeetDual (Fin.last (n + 1)) g A J} := by
    ext x
    simp only [isTopMark_iff_isMeetDual, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      IsMeetDual, meetPairing, M, ContinuousLinearMap.comp_apply, hPJ]
  show IsOpen {x : X | IsTopMark g (w x) (D x)}
  rw [e]
  exact hM.isOpen_inter_preimage hU (isOpen_setOf_isMeetDual _ g J)

variable (g) in
/-- **The starting frames of the data deform to smooth ones**, the marks kept. -/
theorem hasSmoothing_topStart [Finite ι] : HasSmoothing (topStart g) := by
  intro l F x' hx
  let G₀ : InnerProduct (k + (n + 1 + 1)) := ⟨1, Matrix.PosDef.one⟩
  obtain ⟨δ, hδc, hδpos, hδ⟩ := exists_margin (isOpen_setOf_isTopMark (g := g) G₀)
  let x : C(ExtSimplex l, CapFrames k (n + 1)) :=
    (⟨fun q ↦ q.1.1, continuous_fst.comp continuous_subtype_val⟩ :
      C(TopData g, CapFrames k (n + 1))).comp x'
  let e : C(TopData g, ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) ×
      ((Fin (n + 2) → Fin (k + (n + 2)) → ℝ) × (Fin (k + (n + 2)) → ℝ))) :=
    (topStart g).prodMk ⟨fun q ↦ (q.1.2.1, q.1.2.2.2),
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))⟩
  have he : ∀ q, e q ∈ {y : ((Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) ×
      ((Fin (n + 2) → Fin (k + (n + 2)) → ℝ) × (Fin (k + (n + 2)) → ℝ)) |
      IsTopMark g (y.2.1, G₀, y.2.2) ((horizontalIncl k (n + 1)).comp y.1)} := fun q ↦ by
    show IsTopMark g (q.1.2.1, G₀, q.1.2.2.2) ((horizontalIncl k (n + 1)).comp (startDir q.1.1))
    rw [horizontalIncl_comp_startDir]
    exact ⟨q.2.det_ne_zero, q.2.pairing_pos⟩
  obtain ⟨b, hbc, hb, hpush⟩ := exists_startDir_push x
  obtain ⟨G, hG, hnear, hGF⟩ := exists_isSmooth_near_of_pos (g := fun s ↦ startDir (x s))
    (startDir.comp x).continuous hx (hbc.min (hδc.comp (e.comp x').continuous))
    fun s ↦ lt_min (hb s) (hδpos _ (he (x' s)))
  have hGc : Continuous G := by
    obtain ⟨G', hG', hG''⟩ := hG
    exact (hG'.continuous.comp continuous_subtype_val).congr hG''
  obtain ⟨H, hstart, hfix⟩ := hpush
    ⟨fun s ↦ G s - startDir (x s), hGc.sub (startDir.comp x).continuous⟩
    fun s ↦ (hnear s).trans_le (min_le_left _ _)
  have hmem : ∀ p : I × ExtSimplex l, IsTopMark g (x' p.2).1.2 ((H p).1 0) := fun ⟨t, s⟩ ↦ by
    have h := hδ _ (he (x' s)) (startDir (H (t, s)), (e (x' s)).2) (lt_of_le_of_lt ?_
      ((hnear s).trans_le (min_le_right _ _)))
    · rw [← horizontalIncl_comp_startDir]
      exact ⟨h.det_ne_zero, h.pairing_pos⟩
    show max ‖startDir (H (t, s)) - startDir (x s)‖ ‖(e (x' s)).2 - (e (x' s)).2‖ ≤ _
    rw [hstart, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1, sub_self, norm_zero]
    exact max_le (mul_le_of_le_one_left (norm_nonneg _) t.2.2) (norm_nonneg _)
  let W : C(I × ExtSimplex l, Mark k (n + 1)) :=
    ⟨fun p ↦ (x' p.2).1.2,
      continuous_snd.comp (continuous_subtype_val.comp (x'.continuous.comp continuous_snd))⟩
  refine ⟨⟨fun p ↦ ⟨(H p, W p), hmem p⟩, (H.prodMk W).continuous.subtype_mk _⟩,
    fun s ↦ Subtype.ext (Prod.ext (hfix 0 s (Or.inl rfl)) rfl),
    Generation.isSmooth_congr hG fun s ↦ ?_,
    fun i hi t s hs ↦ Subtype.ext (Prod.ext (hfix t s (Or.inr ?_)) rfl)⟩
  · show G s = startDir (H (1, s))
    simp [hstart]
  · show G s - startDir (x s) = 0
    rw [hGF i hi s hs]
    exact sub_self _

variable (g) in
/-- **The families of data with smooth starting frames.** -/
abbrev topDataSet :
    SSet.Subcomplex (ContinuousMap.yonedaPresheaf extSimplexTop (TopData g) : SSet.{0}) :=
  smoothPart (topStart g)

end TangleGeneral.Higher

end
