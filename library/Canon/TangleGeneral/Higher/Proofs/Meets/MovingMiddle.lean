import Canon.TangleGeneral.Higher.Proofs.Meets.LabelShift
import Canon.TangleGeneral.Higher.Proofs.Meets.OldShear

/-!
# The moved configurations with moving marks in the middle

At every axis the shear of a map to squeeze adds to the covector of the axis multiples of the
covectors of the coordinates read in the rows, as soon as these read their rows.  The middle of the
step of the axis does not see such a change, so the configurations of births over any parameters,
moved by the squeezed maps, with marks which read the models, sheared and carried along, lie in
the middle.

## Main definitions

* `TangleGeneral.Higher.ReadsTimedRows p v`: the marks reading the rows with times.

## Main results

* `TangleGeneral.Higher.exists_shearRowMark_axis_eq`: the sheared covector of the axis.
* `TangleGeneral.Higher.good_middleCondition_shearRowMark`: the middle does not see the shear.
* `TangleGeneral.Higher.movedConfiguration_mem_middle`: **the moved configurations are in the
  middle.**
* `TangleGeneral.Higher.readsTimedRows_topCovectors`: the top marks read the rows with times.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Matrix
open HigherBord HigherTangle CobordismGeneral
open HigherCat (extSimplexTop)
open CobordismGeneral.Generation (cubePairIndex cubeRegion)
open TangleGeneral.Generation (pairIntervals)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Values (shape corepToRepresentable)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {p : Fin (n + 2)}

/-- The covectors of a mark up to the axis vanish on the last time, and those of the coordinates
read in rows read their rows. -/
def ReadsTimedRows (p : Fin (n + 2)) (v : Mark k (n + 1)) : Prop :=
  (∀ a, a ≤ p → v.1 a ⬝ᵥ lastUnit k (n + 1) = 0) ∧
    ∀ a, ∀ h : HasRow p a, ∀ w,
      v.1 a ⬝ᵥ horizontalIncl k (n + 1) w = w (coordRow p a h.1)

/-- **The top covectors read the rows with times.** -/
theorem readsTimedRows_topCovectors {b : Bool}
    {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {v : Mark k (n + 1)}
    (hv : v.1 = topCovectors b D) : ReadsTimedRows (Fin.last (n + 1)) v := by
  refine ⟨fun a _ ↦ ?_, fun a ha w ↦ ?_⟩
  · rw [hv, dotProduct_comm, lastUnit, single_dotProduct, one_mul, topCovectors]
    split_ifs
    · simp [horizontalIncl]
    · simp [rowCovectors]
      omega
  · have hne : a ≠ 0 := fun e ↦ by
      have := ha.2
      simp [e] at this
    rw [hv, topCovectors, if_neg hne]
    exact readsRows_rowCovectors (Fin.last (n + 1)) v.2.1 v.2.2 a ha.1 (coordRow _ a ha.1)
      (by have := ha.2; simp at this ⊢; omega) w

variable {A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)} {δ : ℝ}
  {v : Mark k (n + 1)}

/-- **The sheared covector of the axis** is that of the mark and multiples of the earlier ones,
those of the rows with times by the entries of the shear. -/
theorem exists_shearRowMark_axis_eq (h : IsRowPositive p A δ) (hv : ReadsTimedRows p v) :
    ∃ c : Fin (p : ℕ) → ℝ, (∀ a, ¬ HasRow p (a.castLE p.isLt.le : Fin (n + 2)) → c a = 0) ∧
      (∀ a (ha : HasRow p (a.castLE p.isLt.le : Fin (n + 2))), c a =
        axisShift A (Pi.single (coordRow p _ ha.1) 1) (Fin.last (k + n))) ∧
      (shearRowMark p A v).1 p =
        v.1 p + ∑ a : Fin (p : ℕ), c a • v.1 (a.castLE p.isLt.le) := by
  classical
  set U := axisShift A with hU
  let d : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) (Fin.last (k + n))).comp
      (U - ContinuousLinearMap.id ℝ _)
  have hd : ∀ y, d y = U y (Fin.last (k + n)) - y (Fin.last (k + n)) := fun y ↦ rfl
  have hlast : IsRow p (Fin.last (k + n) : Fin (k + (n + 1))) := isRow_last p
  have hoff : ∀ r, ¬ IsRow p r → d (Pi.single r 1) = 0 := fun r hr ↦ by
    have hne : ∀ i, IsRow p i → (Pi.single r 1 : Fin (k + (n + 1)) → ℝ) i = 0 := fun i hi ↦
      Pi.single_eq_of_ne (fun e : i = r ↦ hr (e ▸ hi)) _
    simp [hd, hU, axisShift, h.apply_of_rows _ hne, hne _ hlast]
  have hax : d (Pi.single (Fin.last (k + n)) 1) = 0 := by
    have hc := h.axisEntry_pos.ne'
    have e := apply_axisShift_last hc (A := A) (Pi.single (Fin.last (k + n)) 1)
    have e₁ : U (Pi.single (Fin.last (k + n)) 1) =
        U (Pi.single (Fin.last (k + n)) 1) (Fin.last (k + n)) •
          Pi.single (Fin.last (k + n)) 1 := funext fun r ↦ by
      by_cases hr : r = Fin.last (k + n)
      · subst hr; simp
      · rw [hU, axisShift_apply_of_ne _ hr]; simp [hr]
    rw [← hU, e₁, map_smul, Pi.smul_apply, Pi.single_eq_same, mul_one, smul_eq_mul] at e
    rw [hd, mul_right_cancel₀ hc (e.trans (one_mul _).symm), Pi.single_eq_same, sub_self]
  let c : Fin (n + 2) → ℝ := fun a ↦
    if ha : HasRow p a then d (Pi.single (coordRow p a ha.1) 1) else 0
  refine ⟨fun a ↦ c (a.castLE p.isLt.le), fun a ha ↦ dif_neg ha, fun a ha ↦ ?_,
    dotProduct_eq _ _ fun x ↦ ?_⟩
  · have hne : (coordRow p _ ha.1 : Fin (k + (n + 1))) ≠ Fin.last (k + n) := fun e ↦ by
      have : k + (n + 1) + (a : ℕ) - ((p : ℕ) + 1) = k + n := congrArg Fin.val e
      have := a.isLt
      have : (p : ℕ) + 1 ≤ n + 1 + a := ha.2
      omega
    simp only [c, dif_pos ha, hd, Pi.single_eq_of_ne hne.symm, sub_zero, hU]
  have hx : x = horizontalIncl k (n + 1) (horizontal k (n + 1) x) +
      x (Fin.last (k + (n + 1))) • lastUnit k (n + 1) := by
    refine funext (Fin.lastCases ?_ fun r ↦ ?_)
    · simp [horizontalIncl, lastUnit]
    · simp [horizontalIncl, horizontal, lastUnit, Fin.castSucc_ne_last]
  have hlast' : (shearRowMark p A v).1 p ⬝ᵥ lastUnit k (n + 1) = 0 := by
    show Function.update v.1 p _ p ⬝ᵥ _ = _
    rw [Function.update_self, ← dotProduct_mulVec, LinearMap.toMatrix'_mulVec,
      show (horizontalLift (axisShift A)).toLinearMap (lastUnit k (n + 1)) = lastUnit k (n + 1) from
        funext (Fin.lastCases (horizontalLift_last _ _) fun r ↦ ?_)]
    · exact hv.1 p le_rfl
    · refine (horizontalLift_castSucc _ _ _).trans ?_
      rw [show horizontal k (n + 1) (lastUnit k (n + 1)) = 0 from
        funext fun i ↦ by simp [horizontal, lastUnit, Fin.castSucc_ne_last]]
      simp [lastUnit, Fin.castSucc_ne_last]
  have hp' : HasRow p p := ⟨le_rfl, by omega⟩
  have hcoord : (coordRow p p hp'.1 : Fin (k + (n + 1))) = Fin.last (k + n) :=
    Fin.ext (by simp; omega)
  set y := horizontal k (n + 1) x
  have hle : ∀ a : Fin (p : ℕ), (a.castLE p.isLt.le : Fin (n + 2)) ≤ p := fun a ↦
    Fin.le_def.2 a.isLt.le
  rw [hx]
  simp only [dotProduct_add, dotProduct_smul, add_dotProduct, sum_dotProduct, smul_dotProduct,
    hlast', hv.1 p le_rfl, hv.1 _ (hle _), smul_eq_mul, mul_zero, add_zero,
    Finset.sum_const_zero]
  have hsheared : (shearRowMark p A v).1 p ⬝ᵥ horizontalIncl k (n + 1) y =
      U y (Fin.last (k + n)) := by
    show Function.update v.1 p _ p ⬝ᵥ _ = _
    rw [Function.update_self, vecMul_horizontalLift_dotProduct, hv.2 p hp', hcoord]
  rw [hsheared, hv.2 p hp', hcoord,
    show U y (Fin.last (k + n)) = y (Fin.last (k + n)) + d y by rw [hd]; ring]
  refine congrArg _ ?_
  conv_lhs => rw [pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, smul_eq_mul]
  -- reindex the rows by their coordinates
  have e : ∀ r, y r * d (Pi.single r 1) =
      if IsRow p r then (fun a : Fin (n + 2) ↦ c a * v.1 a ⬝ᵥ horizontalIncl k (n + 1) y)
        (rowCoord p r) else 0 := fun r ↦ by
    by_cases hr : IsRow p r
    · have hha : HasRow p (rowCoord p r) :=
        ⟨Fin.le_def.2 (by simp; omega), by have := hr.1; simp; omega⟩
      have hcr : (coordRow p (rowCoord p r) hha.1 : Fin (k + (n + 1))) = r :=
        Fin.ext (by have := hr.2; simp; omega)
      simp only [if_pos hr, c, dif_pos hha, hv.2 _ hha, hcr, mul_comm]
    · rw [if_neg hr, hoff r hr, mul_zero]
  rw [Finset.sum_congr rfl fun r _ ↦ e r,
    sum_isRow (fun a : Fin (n + 2) ↦ c a * v.1 a ⬝ᵥ horizontalIncl k (n + 1) y)]
  -- only the coordinates below the axis are left
  have hzero : ∀ a : Fin (n + 2), ¬ (a : ℕ) < p →
      (if HasRow p a then c a * v.1 a ⬝ᵥ horizontalIncl k (n + 1) y else 0) = 0 := fun a ha ↦ by
    by_cases hh : HasRow p a
    · obtain rfl : a = p := le_antisymm hh.1 (Fin.le_def.2 (not_lt.1 ha))
      simp only [if_pos hh, c, dif_pos hh, hcoord, hax, zero_mul]
    · rw [if_neg hh]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ ↦ a.castLE p.isLt.le) (fun _ _ _ ↦ Finset.mem_univ _)
    (fun a₁ _ _ a₂ _ _ e ↦ Fin.castLE_injective _ e) (fun a _ ha ↦ ?_) fun a _ _ ↦ ?_
  · have hlt : (a : ℕ) < p := by
      by_contra hlt
      exact ha (hzero a hlt)
    refine ⟨⟨a, hlt⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
    intro h0
    by_cases hh : HasRow p a
    · exact ha (by rw [if_pos hh]; exact h0)
    · exact ha (if_neg hh)
  · by_cases hh : HasRow p (a.castLE p.isLt.le : Fin (n + 2))
    · rw [if_pos hh]
    · rw [if_neg hh]
      simp only [c, dif_neg hh, zero_mul]

/-- **The middle of the step of the axis does not see the shear.** -/
theorem good_middleCondition_shearRowMark (h : IsRowPositive p A δ) (hv : ReadsTimedRows p v)
    {U : Set (Canon.Bordism.Ambient (k + (n + 1 + 1)))}
    {e : Canon.Bordism.Ambient (k + (n + 1 + 1))}
    (hG : (middleCondition k (n + 1) ((p : ℕ) + 1)).Good U e v) :
    (middleCondition k (n + 1) ((p : ℕ) + 1)).Good U e (shearRowMark p A v) := by
  obtain ⟨c, -, -, htop⟩ := exists_shearRowMark_axis_eq h hv
  intro f hf x hx hcrit
  have hlab : ∀ a : Fin (n + 2), (a : ℕ) < (p : ℕ) →
      readLabels (shearRowMark p A v) f a = readLabels v f a := fun a ha ↦ by
    unfold readLabels
    simp only [shearRowMark_of_ne (fun e : a = p ↦ by simp [e] at ha)]
  have htop' : readLabels (shearRowMark p A v) f p = readLabels v f p +
      ∑ a : Fin (p : ℕ), c a • readLabels v f (a.castLE p.isLt.le) := funext fun i ↦ by
    simp only [readLabels, htop, add_dotProduct, sum_dotProduct, smul_dotProduct, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply]
  rcases hG f hf x hx hcrit with ⟨i, hi, hm⟩ | ⟨i, hi, hb⟩
  · exact Or.inl ⟨i, hi, isMorse_of_shearLabel (Nat.le_of_lt_succ p.isLt) c
      (D' := criticalData x (readLabels (shearRowMark p A v) f))
      (D := criticalData x (readLabels v f)) rfl hlab htop' hi hm⟩
  · exact Or.inr ⟨i, hi, isBirth_of_shearLabel (Nat.le_of_lt_succ p.isLt) c
      (D' := criticalData x (readLabels (shearRowMark p A v) f))
      (D := criticalData x (readLabels v f)) rfl hlab htop' rfl (by omega) hb⟩

/-! ### The configurations -/

variable {S : SSet.{0}}
  (A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) →
    (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
  (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z))
  (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, ∃ δ, IsRowPositive p (A z y) δ)
  (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len), A (S.map φ z) s.1 = A z (ExtSimplex.map φ.unop.toOrderHom s).1)
  (ι : S ⟶ (rowFrameSet k (n + 1) p : SSet.{0}))

/-- The moved configurations are placed. -/
theorem isPlacedOver_movedPairFamily_region :
    (movedPairFamily ι A hA hpos hAmap).IsPlacedOver
      (pairIntervals (𝟙 (cubePairIndex (k + n))))
      ((shape (cubeRegion (k + n))).ι ≫ corepToRepresentable _) :=
  fun x z ↦ (isSqueezedBirth_movedPair ι A hA hpos z (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    contDiff_const).isPlaced_sheet (contDiff_pairAxisProfile true contDiff_const)
      (isPairPlaced_pairIntervals x.1.unop x.2)

variable (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (n + 1)))
  (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (n + 2)) → ℝ))
  (hμ : ReadsModels ι μ)
  (hμ' : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len),
    ReadsTimedRows p ((show C(ExtSimplex L.unop.len, Mark k (n + 1)) from μ.app L z) s))

include hμ hμ' in
/-- **The moved configurations with the sheared marks carried are in the middle of the step.** -/
theorem movedConfiguration_mem_middle {K : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + n))).toDiagram ⋙ tensorRight S).obj K).obj L) :
    (markedSub (middleCondition k (n + 1) ((p : ℕ) + 1)) (baseMap 0 k (n + 2))).Mem
      (((movingMark ((movedPairFamily ι A hA hpos hAmap).toTang pairIntervals_spatial
          (isPlacedOver_movedPairFamily_region A hA hpos hAmap ι))
        (squeezedMarks A hA hpos hAmap η (shearedMarks A hA hpos hAmap μ))).app K).app L z) :=
  MemberFamily.mem_classCondition_linearImage (pairFamily ι true)
    (A := squeezeMoves (p := p) A) (hA := fun z ↦ contDiff_squeezePath (hA z) (hpos z))
    (hu := fun z w ↦ isUnit_squeezePath (hpos z w.1).choose_spec w.2)
    (h₀ := fun _ _ ↦ squeezePath_zero _)
    (hAmap := fun φ z s t ↦ congrArg (fun B ↦ squeezePath p B t) (hAmap φ z s))
    pairIntervals_spatial (isPlacedOver_pairFamily ι) η (shearedMarks A hA hpos hAmap μ)
    (fun {K L} z ↦ by
      refine movingMark_mem_of_good (m := n + 1) _ (w := μ) (fun z t U e h ↦
        good_middleCondition_shearRowMark (hpos z t.1).choose_spec (hμ' z t) h) z ?_
      exact (isFlatBirth_pairFamily ι true z.2).tangle_movingMark_mem_of_reads
        (contDiff_pairAxisProfile true contDiff_const)
        (isPairPlaced_pairIntervals z.1.1.unop z.1.2) _ _ (hμ z.2)
        fun t X hd _ J hneg hpos _ ↦ isBeforeBirths_iff.2
          ((deriv_deriv_pairAxisProfile_ne_zero hd).lt_or_gt.elim (fun e ↦ Or.inr (hneg e))
            fun e ↦ Or.inl (J.isInFiltration_succ.2 (Or.inl ⟨_, le_rfl, hpos e⟩))))
    (fun _ _ ↦ 1) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl)
    (isPlacedOver_movedPairFamily_region A hA hpos hAmap ι)
    (fun x z _ _ h0 hb ↦
      (Member.IsSqueezedBirth.mem_boxFamily_iff (isFlatBirth_pairFamily ι true z)
        (isSqueezedBirth_movedPair ι A hA hpos z (fun _ ↦ ⟨zero_le_one, le_rfl⟩) contDiff_const)
        (contDiff_pairAxisProfile true contDiff_const)
        (isPairPlaced_pairIntervals x.1.unop x.2) h0).1 hb) z

end TangleGeneral.Higher
