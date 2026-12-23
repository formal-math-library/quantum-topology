import Canon.TangleGeneral.Higher.Proofs.Meets.JetTurns
import Canon.TangleGeneral.Higher.Proofs.Meets.TopStart
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.DataPath

/-!
# The data of saddles at the top index model turns with signs

The paths of frames with marks at the top index of a meet are the turns from the frames of the
meet with a sign: a mark contracts to the covectors dual to a completed dual framing, the weights
moving into the frames, and only the sign of the covectors on the turn remains.  So the families
with smooth starting frames model the turns with signs.

## Main definitions

* `TangleGeneral.Higher.topRead g hone`: the scaled turns with the signs.
* `TangleGeneral.Higher.topBases g`: the inverse bases over the scaled paths.

## Main results

* `TangleGeneral.Higher.topRead_eq`: the reading through the bases.
* `TangleGeneral.Higher.isWeakEquivalence_topDataSet_read`: **they model the turns with signs.**
-/

open CategoryTheory Matrix Set HigherBord HigherCat HigherTangle
open TangleGeneral.Generation (smoothPart HasSmoothing)
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {ι : Type*} {g : ι → Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}

/-- A path of frames with a mark fitting it has its scaled turn and determinant among the turns
with signs. -/
theorem mem_signedTurns_of_isTopMark (hone : ∃ i, g i = 1) (q : TopData g) :
    (normalTurn (q.1.2.2.2, CapFrames.plane q.1.1), covectorDet (q.1.2, CapFrames.plane q.1.1)) ∈
      signedTurns g := by
  refine ⟨?_, fun h0 ↦ q.2.det_ne_zero ?_⟩
  · rw [normalTurn_plane]
    refine (CapFrames.startDir_lift_mem_iff (fun _ _ hC ↦ mem_meetFrames_comp_iff hC) _).2 ?_
    show (horizontal k (n + 1)).comp ((scaledFrames (q.1.2.2.2, q.1.1)).1 0) ∈ _
    rw [scaledFrames_zero]
    exact q.2.mem_meetFrames hone
  · have e : (q.1.1.lift.1 0).comp (q.1.1.change 0) = q.1.1.1 0 :=
      ContinuousLinearMap.ext (q.1.1.lift_change 0)
    rw [← e, covectorValues_eq_mul, ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix'_comp,
      ← Matrix.mul_assoc, det_mul, ← covectorValues_eq_mul]
    exact mul_eq_zero_of_left h0 _

variable (g) in
/-- **The scaled turns of the data with the signs of their covectors.** -/
def topRead (hone : ∃ i, g i = 1) : C(TopData g,
    {γ : CapTurn k (n + 1) // startDir (CapTurn.frames γ) ∈ meetFrames (Fin.last (n + 1)) g} ×
      Bool) :=
  turnWithSign.comp ⟨fun q ↦
    ⟨(normalTurn (q.1.2.2.2, CapFrames.plane q.1.1), covectorDet (q.1.2, CapFrames.plane q.1.1)),
      mem_signedTurns_of_isTopMark hone q⟩,
    Continuous.subtype_mk ((normalTurn.continuous.comp
      ((continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_subtype_val))).prodMk
        (CapFrames.plane.continuous.comp (continuous_fst.comp continuous_subtype_val)))).prodMk
      (covectorDet.continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
        (CapFrames.plane.continuous.comp (continuous_fst.comp continuous_subtype_val))))) _⟩

variable (g) in
/-- The bases inverse to the covectors of the data, over the scaled paths. -/
def topBases : C(TopData g, SignedDuals g) :=
  ⟨fun q ↦ ⟨(scaledFrames (q.1.2.2.2, q.1.1), ((covectorValues q.1.2 (q.1.1.1 0))⁻¹)ᵀ), by
      refine ⟨?_, ?_⟩
      · rw [det_transpose, det_nonsing_inv]
        simpa using q.2.det_ne_zero
      · have e : topDual ((covectorValues q.1.2 (q.1.1.1 0))⁻¹)ᵀ = markDual q.1.2 (q.1.1.1 0) := by
          simp [topDual, markDual]
        rw [e, show startDir (scaledFrames (q.1.2.2.2, q.1.1)) = markFrame q.1.2 (q.1.1.1 0) from
          congrArg (horizontal k (n + 1)).comp (scaledFrames_zero _ _)]
        exact q.2.isMeetDual⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact scaledFrames.continuous.comp
        ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
          continuous_subtype_val))).prodMk (continuous_fst.comp continuous_subtype_val))
    · refine Continuous.matrix_transpose (continuous_iff_continuousAt.2 fun q ↦ ?_)
      have hc : Continuous fun q : TopData g ↦ covectorValues q.1.2 (q.1.1.1 0) :=
        continuous_matrix fun a i ↦ by
          have hβ : Continuous fun q : TopData g ↦ q.1.2.1 a :=
            (continuous_apply a).comp
              (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
          refine hβ.dotProduct ?_
          exact (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).eval
            continuous_const).clm_apply continuous_const)
      exact (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt
        (Units.mk0 _ q.2.det_ne_zero))).comp
          (f := fun q : TopData g ↦ covectorValues q.1.2 (q.1.1.1 0))
          hc.continuousAt⟩

/-- The covectors with given values on a frame which vanish on the kernel of its left inverse. -/
def dualCovectors (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) : Fin (n + 1) → Fin (k + (n + 1)) → ℝ :=
  fun a r ↦ (B * (leftInverse D).toLinearMap.toMatrix') a r

/-- They have these values. -/
theorem covectorValues_dualCovectors (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    {D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} (hD : Function.Injective D)
    (G : InnerProduct (k + (n + 1))) (t : Fin (k + (n + 1)) → ℝ) :
    covectorValues (dualCovectors B D, G, t) D = B := by
  rw [covectorValues_eq_mul, show Matrix.of (dualCovectors B D, G, t).1 =
    B * (leftInverse D).toLinearMap.toMatrix' from rfl, Matrix.mul_assoc,
    ← LinearMap.toMatrix'_comp,
    show (leftInverse D).toLinearMap ∘ₗ D.toLinearMap = LinearMap.id from
      LinearMap.ext fun v ↦ leftInverse_apply hD v, LinearMap.toMatrix'_id, Matrix.mul_one]

/-- They move continuously with values and injective frames. -/
theorem continuous_dualCovectors {Z : Type} [TopologicalSpace Z]
    {B : Z → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {f : Z → CapFrames k n} (hB : Continuous B)
    (hf : Continuous f) : Continuous fun z ↦ dualCovectors (B z) ((f z).1 0) := by
  have hL : Continuous fun z ↦ leftInverse ((f z).1 0) :=
    continuous_iff_continuousAt.2 fun z ↦ ContinuousAt.comp (g := leftInverse)
      (f := fun z ↦ (f z).1 0) (continuousAt_leftInverse ((f z).2.1 0))
      ((continuous_subtype_val.comp hf).eval continuous_const).continuousAt
  have hM : Continuous fun z ↦ (leftInverse ((f z).1 0)).toLinearMap.toMatrix' :=
    continuous_matrix fun a i ↦ by
      simp only [LinearMap.toMatrix'_apply]
      exact (continuous_apply a).comp (hL.clm_apply continuous_const)
  exact continuous_pi fun a ↦ continuous_pi fun r ↦ (hB.matrix_mul hM).matrix_elem a r

/-- The values are linear in the covectors. -/
theorem covectorValues_combo (a b : ℝ) (u v : Fin (n + 1) → Fin (k + (n + 1)) → ℝ)
    (G : InnerProduct (k + (n + 1))) (t : Fin (k + (n + 1)) → ℝ)
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    covectorValues (a • u + b • v, G, t) D =
      a • covectorValues (u, G, t) D + b • covectorValues (v, G, t) D := by
  simp only [covectorValues_eq_mul]
  rw [show Matrix.of (a • u + b • v, G, t).1 =
    a • Matrix.of (u, G, t).1 + b • Matrix.of (v, G, t).1 from rfl, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul]

/-- Covectors divided by the scales have the same values on scaled frames. -/
theorem covectorValues_undo (u : Fin (n + 1) → Fin (k + (n + 1)) → ℝ)
    (G : InnerProduct (k + (n + 1))) (t s : Fin (k + (n + 1)) → ℝ)
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    covectorValues ((fun a r ↦ u a r * Real.exp (-(1 * (s r / 2)))), G, t)
        ((weightScale 1 s).comp D) = covectorValues (u, G, t) D :=
  Matrix.ext fun a i ↦ by
    simp only [covectorValues, Matrix.of_apply, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    show u a r * Real.exp (-(1 * (s r / 2))) * weightScale 1 s (D (Pi.single i 1)) r = _
    rw [weightScale_apply, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_mul]

variable (g) in
/-- A base gives the covectors with the inverse values, without weights. -/
def topBack : C(SignedDuals g, TopData g) :=
  ⟨fun p ↦ ⟨(p.1.1, (dualCovectors (p.1.2ᵀ)⁻¹ (p.1.1.1 0), ⟨1, Matrix.PosDef.one⟩, 0)), by
    have hu : IsUnit (p.1.2ᵀ).det := ((det_transpose _).trans_ne p.2.1).isUnit
    have hr := covectorValues_dualCovectors (k := k) (p.1.2ᵀ)⁻¹ (p.1.1.2.1 0)
      ⟨1, Matrix.PosDef.one⟩ 0
    refine isTopMark_iff_isMeetDual.2 ⟨hr.symm ▸ (isUnit_nonsing_inv_det _ hu).ne_zero, ?_⟩
    have hd : markDual (dualCovectors (p.1.2ᵀ)⁻¹ (p.1.1.1 0), ⟨1, Matrix.PosDef.one⟩, 0)
        (p.1.1.1 0) = topDual p.1.2 := by
      refine congrArg LinearMap.toContinuousLinearMap ?_
      rw [hr, nonsing_inv_nonsing_inv _ hu]
    rw [hd, markFrame]
    convert p.2.2 using 1
    refine ContinuousLinearMap.ext fun v ↦ funext fun r ↦ ?_
    show Real.exp (1 * (0 / 2)) * _ = _
    simp [startDir, horizontal]⟩, by
    refine Continuous.subtype_mk ((dualPath g).continuous.prodMk
      ((continuous_dualCovectors ?_ (dualPath g).continuous).prodMk continuous_const)) _
    exact continuous_iff_continuousAt.2 fun p ↦
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (Units.mk0 _
        ((det_transpose _).trans_ne p.2.1)))).comp
        (f := fun p ↦ (dualBase g p)ᵀ) (dualBase g).continuous.matrix_transpose.continuousAt⟩

/-- Its bases are the given ones. -/
theorem topBases_topBack (p : SignedDuals g) : topBases g (topBack g p) = p := by
  refine Subtype.ext (Prod.ext (scaledFrames_zero_weights _) ?_)
  show ((covectorValues (dualCovectors (p.1.2ᵀ)⁻¹ (p.1.1.1 0), ⟨1, Matrix.PosDef.one⟩, 0)
    (p.1.1.1 0))⁻¹)ᵀ = p.1.2
  rw [covectorValues_dualCovectors (k := k) _ (p.1.1.2.1 0),
    nonsing_inv_nonsing_inv _ ((det_transpose _).trans_ne p.2.1).isUnit, transpose_transpose]

/-- **Weights move into the frames**, inner products to the standard one and covectors to the
combinations of the left inverses of the frames, the values and the scaled frame staying. -/
theorem homotopic_topBack :
    (ContinuousMap.id (TopData g)).Homotopic ((topBack g).comp (topBases g)) := by
  let G₀ : InnerProduct (k + (n + 1 + 1)) := ⟨1, Matrix.PosDef.one⟩
  let f : I × TopData g → CapFrames k (n + 1) := fun z ↦
    scaledFrames ((z.1 : ℝ) • z.2.1.2.2.2, z.2.1.1)
  let B : I × TopData g → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := fun z ↦
    covectorValues z.2.1.2 (z.2.1.1.1 0)
  let β : I × TopData g → Fin (n + 2) → Fin (k + (n + 2)) → ℝ := fun z ↦
    (1 - (z.1 : ℝ)) •
        (fun a r ↦ z.2.1.2.1 a r * Real.exp (-(1 * (((z.1 : ℝ) • z.2.1.2.2.2) r / 2)))) +
      (z.1 : ℝ) • dualCovectors (B z) ((f z).1 0)
  let G : I × TopData g → InnerProduct (k + (n + 1 + 1)) := fun z ↦
    ⟨_, posDef_line z.2.1.2.2.1.2 G₀.2 z.1.2⟩
  let w : I × TopData g → Mark k (n + 1) := fun z ↦ (β z, G z, (1 - (z.1 : ℝ)) • z.2.1.2.2.2)
  have hrows : ∀ z, covectorValues (w z) ((f z).1 0) = B z := fun z ↦ by
    refine (covectorValues_combo _ _ _ _ (G z) _ _).trans ?_
    rw [covectorValues_dualCovectors (B z) ((f z).2.1 0) (G z),
      show (f z).1 0 = _ from scaledFrames_zero _ _, covectorValues_undo]
    show (1 - (z.1 : ℝ)) • B z + (z.1 : ℝ) • B z = B z
    rw [← add_smul, sub_add_cancel, one_smul]
  have hframe : ∀ z, markFrame (w z) ((f z).1 0) = markFrame z.2.1.2 (z.2.1.1.1 0) := fun z ↦ by
    refine congrArg (horizontal k (n + 1)).comp (ContinuousLinearMap.ext fun v ↦ funext fun r ↦ ?_)
    rw [show (f z).1 0 = _ from scaledFrames_zero _ _]
    show weightScale 1 ((1 - (z.1 : ℝ)) • z.2.1.2.2.2)
      (weightScale 1 ((z.1 : ℝ) • z.2.1.2.2.2) (z.2.1.1.1 0 v)) r = weightScale 1 _ _ r
    simp only [weightScale_apply, ← mul_assoc, ← Real.exp_add, Pi.smul_apply, smul_eq_mul]
    ring_nf
    rfl
  have hmem : ∀ z, IsTopMark g (w z) ((f z).1 0) := fun z ↦
    ⟨(hrows z).symm ▸ z.2.2.det_ne_zero, by
      rw [hrows z, hframe z]
      exact z.2.2.pairing_pos⟩
  have hc : Continuous fun z ↦ (f z, w z) := by
    have ht : Continuous fun z : I × TopData g ↦ (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hm : Continuous fun z : I × TopData g ↦ z.2.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    have hp : Continuous fun z : I × TopData g ↦ z.2.1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have hu : Continuous fun z : I × TopData g ↦ z.2.1.2.1 := continuous_fst.comp hm
    have hs : Continuous fun z : I × TopData g ↦ z.2.1.2.2.2 :=
      continuous_snd.comp (continuous_snd.comp hm)
    have hf : Continuous f := scaledFrames.continuous.comp ((ht.smul hs).prodMk hp)
    have hB : Continuous B := continuous_matrix fun a i ↦
      ((continuous_apply a).comp hu).dotProduct
        (((continuous_subtype_val.comp hp).eval continuous_const).clm_apply continuous_const)
    have hdiv : Continuous fun z : I × TopData g ↦ fun a r ↦
        z.2.1.2.1 a r * Real.exp (-(1 * (((z.1 : ℝ) • z.2.1.2.2.2) r / 2))) :=
      continuous_pi fun a ↦ continuous_pi fun r ↦
        ((continuous_apply r).comp ((continuous_apply a).comp hu)).mul (Real.continuous_exp.comp
          (continuous_const.mul (((continuous_apply r).comp (ht.smul hs)).div_const 2)).neg)
    have hβ : Continuous β :=
      ((continuous_const.sub ht).smul hdiv).add (ht.smul (continuous_dualCovectors hB hf))
    have hG : Continuous G := Continuous.subtype_mk (((continuous_const.sub ht).smul
      (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp hm)))).add
        (ht.smul continuous_const)) _
    exact hf.prodMk (hβ.prodMk (hG.prodMk ((continuous_const.sub ht).smul hs)))
  refine ⟨{ toFun := fun z ↦ ⟨(f z, w z), hmem z⟩
            continuous_toFun := hc.subtype_mk _
            map_zero_left := fun q ↦ ?_
            map_one_left := fun q ↦ ?_ }⟩
  · refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_)))
    · simp [f, scaledFrames_zero_weights]
    · simp [w, β]
    · simp [w, G]
    · simp [w]
  · refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_)))
    · show scaledFrames ((1 : ℝ) • q.1.2.2.2, q.1.1) = scaledFrames (q.1.2.2.2, q.1.1)
      rw [one_smul]
    · show β (1, q) = dualCovectors ((((covectorValues q.1.2 (q.1.1.1 0))⁻¹)ᵀ)ᵀ)⁻¹
        ((scaledFrames (q.1.2.2.2, q.1.1)).1 0)
      rw [transpose_transpose, nonsing_inv_nonsing_inv _ q.2.det_ne_zero.isUnit]
      simp [β, f, B]
    · show (G (1, q)).1 = 1
      simp [G, G₀]
    · show (1 - (1 : ℝ)) • q.1.2.2.2 = 0
      simp

/-- **Taking bases is a homotopy equivalence.** -/
theorem exists_homotopyEquiv_topBases :
    ∃ e : ContinuousMap.HomotopyEquiv (TopData g) (SignedDuals g), e.toFun = topBases g :=
  ⟨{ toFun := topBases g
     invFun := topBack g
     left_inv := homotopic_topBack.symm
     right_inv := by
      rw [show (topBases g).comp (topBack g) = ContinuousMap.id _ from
        ContinuousMap.ext topBases_topBack] },
    rfl⟩

/-- Scaling keeps the sign of the change from the lift. -/
theorem changeDet_mul_scaledFrames_pos (t : Fin (k + (n + 1 + 1)) → ℝ) (f : CapFrames k (n + 1)) :
    0 < changeDet f * changeDet (scaledFrames (t, f)) := by
  let c : C(I, {x : ℝ // x ≠ 0}) :=
    ⟨fun u ↦ ⟨changeDet (scaledFrames ((u : ℝ) • t, f)), changeDet_ne_zero _⟩,
      (changeDet.continuous.comp (scaledFrames.continuous.comp
        ((continuous_subtype_val.smul continuous_const).prodMk continuous_const))).subtype_mk _⟩
  have h := (signOf_eq_iff_mul_pos (c 0) (c 1)).1
    (PreconnectedSpace.constant inferInstance (signOf.continuous.comp c.continuous))
  simpa [c, scaledFrames_zero_weights] using h

/-- **The data are read as their bases are**: by turns with the signs against the lifts. -/
theorem topRead_eq (hone : ∃ i, g i = 1) (q : TopData g) :
    topRead g hone q = Prod.map (meetPlaneEquiv (Fin.last (n + 1)) g).toFun id
      (dualSign g hone (topBases g q)) := by
  refine Prod.ext (Subtype.ext (normalTurn_plane _ _)) ?_
  set v := q.1.2
  set f := q.1.1
  have e : (f.lift.1 0).comp (f.change 0) = f.1 0 := ContinuousLinearMap.ext (f.lift_change 0)
  have hcd : covectorDet (v, CapFrames.plane f) * changeDet f =
      (covectorValues v (f.1 0)).det := by
    rw [← e, covectorValues_eq_mul v ((f.lift.1 0).comp (f.change 0)),
      ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix'_comp, ← Matrix.mul_assoc, det_mul,
      ← covectorValues_eq_mul, changeDet_apply]
    rfl
  have hpos := changeDet_mul_scaledFrames_pos v.2.2 f
  refine (signOf_eq_iff_mul_pos _ _).2 ?_
  show 0 < covectorDet (v, CapFrames.plane f) *
    ((((covectorValues v (f.1 0))⁻¹)ᵀ).det * changeDet (scaledFrames (v.2.2, f)))
  rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', ← hcd]
  have hc := changeDet_ne_zero f
  have hv : covectorDet (v, CapFrames.plane f) ≠ 0 :=
    left_ne_zero_of_mul (hcd.trans_ne q.2.det_ne_zero)
  have e' : covectorDet (v, CapFrames.plane f) *
      ((covectorDet (v, CapFrames.plane f) * changeDet f)⁻¹ * changeDet (scaledFrames (v.2.2, f))) =
      (changeDet f * changeDet f)⁻¹ * (changeDet f * changeDet (scaledFrames (v.2.2, f))) := by
    field_simp
  rw [e']
  exact mul_pos (inv_pos.2 (mul_self_pos.2 hc)) hpos

variable (g) in
/-- **The data with smooth starting frames model the turns from the frames of the meet with a
sign.** -/
theorem isWeakEquivalence_topDataSet_read [Finite ι] (hone : ∃ i, g i = 1) :
    Canon.IsWeakEquivalence ((topDataSet g).ι ≫ extSing.map (topRead g hone)) := by
  obtain ⟨e₁, he₁⟩ := exists_homotopyEquiv_topBases (g := g)
  obtain ⟨e₂, he₂⟩ := exists_homotopyEquiv_dualSign hone
  let e := (e₁.trans e₂).trans ((meetPlaneEquiv (Fin.last (n + 1)) g).prodCongr
    (ContinuousMap.HomotopyEquiv.refl Bool))
  have he : e.toFun = topRead g hone := ContinuousMap.ext fun q ↦ by
    show Prod.map _ id (e₂.toFun (e₁.toFun q)) = _
    rw [he₁, he₂, topRead_eq]
  rw [← he]
  exact (hasSmoothing_topStart g).isWeakEquivalence_smoothPart_ι.comp
    ((Bridge.isWeakEquivalence_iff _).2 (CobordismLow.isWeakEquivalence_extSing_map e))

end TangleGeneral.Higher

end
