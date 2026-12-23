import Canon.CobordismGeneral.Generation.Proofs.Slopes.Open
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.RowPlane
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedPath

/-!
# Ends of straightening saddles in a meet

In a meet a saddle keeps its tangent plane up to a change of scales off the rows and its Hessian up
to a positive factor and this change.  The factor is large enough when on the negative directions
the form then falls with the squares of the rows, and the change of scales is small enough when
the low vectors over narrow rows become narrow off them.  These are open conditions on factor and
scale, each convex and met by some values.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.rowCoords`: the coordinates of the rows of vectors.
* `TangleGeneral.Higher.SaddleGraph.IsMeetEnd Γ s q`: factors and scales of an end.

## Main results

* `TangleGeneral.Higher.SaddleGraph.isOpen_setOf_isMeetEnd`: openness.
* `TangleGeneral.Higher.SaddleGraph.convex_setOf_isMeetEnd`,
  `SaddleGraph.exists_isMeetEnd`: convexity and existence.
-/

open Set Function HigherBord
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.SaddleGraph

variable {k n j l m : ℕ} (Γ : SaddleGraph k n j l)

/-- The coordinates of the vectors of the plane along the axes of the rows. -/
def rowCoords (s : ExtSimplex l) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (leftInverse (Γ.frame s)).comp ((rowProj k n j).comp (Γ.frame s))

/-- A combination of the axes of the rows is in the plane. -/
theorem frame_rowCoords (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    Γ.frame s (Γ.rowCoords s v) = rowProj k n j (Γ.frame s v) := by
  classical
  have hmem : rowProj k n j (Γ.frame s v) ∈ (Γ.frame s).range := by
    rw [show rowProj k n j (Γ.frame s v) =
        ∑ i, rowProj k n j (Γ.frame s v) i • Pi.single i (1 : ℝ) from pi_eq_sum_univ' _]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : IsRowCoord k n j i
    · refine Submodule.smul_mem _ _ ?_
      obtain ⟨z, hz⟩ := Γ.exists_row_axis s hi.1 ⟨i, hi.2.2⟩ hi.2.1
      exact ⟨z, hz⟩
    · rw [rowProj_apply, if_neg hi, zero_smul]
      exact zero_mem _
  obtain ⟨z, hz⟩ := hmem
  rw [rowCoords, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hz]
  exact congrArg (Γ.frame s) (leftInverse_apply (Γ.injective_frame s) z)

/-- They are a projection. -/
theorem rowCoords_rowCoords (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    Γ.rowCoords s (Γ.rowCoords s v) = Γ.rowCoords s v :=
  Γ.injective_frame s (by rw [frame_rowCoords, frame_rowCoords, rowProj_rowProj])

/-- The rows of a vector. -/
theorem frame_rowCoords_row (hj : j ≤ n) (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) {r : Fin (k + n)}
    (hr : k + n ≤ (r : ℕ) + j) :
    Γ.frame s (Γ.rowCoords s v) r.castSucc = Γ.frame s v r.castSucc := by
  rw [frame_rowCoords, rowProj_apply, if_pos ⟨hj, by simpa using hr, by simp⟩]

/-- The vectors with vanishing rows have none. -/
theorem rowCoords_eq_zero_iff (hj : j ≤ n) (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    Γ.rowCoords s v = 0 ↔ v ∈ Γ.others s := by
  have hneg : ∀ r : Fin (k + n), morseWeight k n j r < 0 ↔ k + n ≤ (r : ℕ) + j := fun r ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [morseWeight_row hj h]; norm_num⟩
    by_contra h'
    rw [morseWeight_other hj h'] at h
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  refine ⟨fun h r hr ↦ ?_, fun h ↦ ?_⟩
  · rw [← Γ.frame_rowCoords_row hj s v ((hneg r).1 hr), h, map_zero, Pi.zero_apply]
  · refine Γ.injective_frame s ?_
    rw [frame_rowCoords, map_zero]
    ext i
    rw [rowProj_apply]
    split_ifs with hi
    · exact h ⟨i, hi.2.2⟩ ((hneg _).2 hi.2.1)
    · rfl

/-- The other part of a vector has vanishing rows. -/
theorem sub_rowCoords_mem_others (hj : j ≤ n) (s : ExtSimplex l) (v : Fin (n + 1) → ℝ) :
    v - Γ.rowCoords s v ∈ Γ.others s :=
  (Γ.rowCoords_eq_zero_iff hj s _).1 (by rw [map_sub, rowCoords_rowCoords, sub_self])

/-- They move smoothly. -/
theorem contDiff_rowCoords : ContDiff ℝ ∞ fun y ↦ Γ.rowCoords (toSimplex y) :=
  Γ.contDiff_leftInverse_frame.clm_comp
    ((contDiff_const (c := rowProj k n j)).clm_comp Γ.contDiff_frame)

/-- So they are continuous. -/
theorem continuous_rowCoords : Continuous Γ.rowCoords :=
  (Γ.contDiff_rowCoords.continuous.comp continuous_subtype_val).congr fun s ↦ by
    simp [toSimplex_val]

/-- **Factors and scales of an end** of straightening in a meet: the factor makes the form fall
with the squares of the rows on the negative directions, and the scale makes low vectors over
narrow rows narrow off them. -/
structure IsMeetEnd (s : ExtSimplex l) (q : ℝ × ℝ) : Prop where
  /-- The factor is above one. -/
  one_lt : 1 < q.1
  /-- The scale is positive. -/
  pos : 0 < q.2
  /-- The form falls with the rows. -/
  fold : ∀ w, w ≠ 0 → w ∈ Γ.negatives s → ∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j →
    q.1 * Γ.hessian s 0 w w + 6 * Γ.frame s w i.castSucc ^ 2 < 0
  /-- Low vectors over narrow rows become narrow. -/
  other : ∀ (w : Fin (n + 1) → ℝ) (Y : ℝ), (w, Y) ≠ 0 → 0 ≤ Y →
    (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → |Γ.frame s w r.castSucc| ≤ 3 * Y) →
      Γ.hessian s 0 w w ≤ 6 * Y ^ 2 → ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j →
        |q.2 * (Γ.frame s w r.castSucc + Γ.restSlope 0 s w r.castSucc)| < Y

/-- The frames, tilts and Hessians at the centres move continuously. -/
theorem continuous_centreData : Continuous Γ.frame ∧ Continuous (Γ.restSlope 0) ∧
    Continuous fun s ↦ Γ.hessian s 0 :=
  ⟨(Γ.contDiff_frame.continuous.comp continuous_subtype_val).congr fun s ↦ by simp [toSimplex_val],
    (Γ.contDiff_restSlope_zero.continuous.comp continuous_subtype_val).congr fun s ↦ by
      simp [toSimplex_val],
    (Γ.contDiff_hessian_zero.continuous.comp continuous_subtype_val).congr fun s ↦ by
      simp [toSimplex_val]⟩

/-- The negative directions form a closed set over the simplex. -/
theorem isClosed_setOf_mem_negatives (hj : j ≤ n) :
    IsClosed {p : ExtSimplex l × (Fin (n + 1) → ℝ) | p.2 ∈ Γ.negatives p.1} := by
  obtain ⟨-, -, hH⟩ := Γ.continuous_centreData
  have e : {p : ExtSimplex l × (Fin (n + 1) → ℝ) | p.2 ∈ Γ.negatives p.1} =
      ⋂ x, {p | Γ.hessian p.1 0 p.2 (x - Γ.rowCoords p.1 x) = 0} := by
    refine Set.ext fun p ↦ ⟨fun h ↦ mem_iInter.2 fun x ↦
      h _ (Γ.sub_rowCoords_mem_others hj p.1 x), fun h y hy ↦ ?_⟩
    have := mem_iInter.1 h y
    rwa [mem_ofPred_eq, (Γ.rowCoords_eq_zero_iff hj p.1 y).2 hy, sub_zero] at this
  rw [e]
  exact isClosed_iInter fun x ↦ isClosed_eq (((hH.comp continuous_fst).clm_apply
    continuous_snd).clm_apply (continuous_const.sub
      ((Γ.continuous_rowCoords.comp continuous_fst).clm_apply continuous_const))) continuous_const

/-- The large factors form an open set. -/
theorem isOpen_setOf_fold (hj : j ≤ n) :
    IsOpen {p : ExtSimplex l × ℝ × ℝ | ∀ w, w ≠ 0 → w ∈ Γ.negatives p.1 → ∀ i : Fin (k + n),
      k + n ≤ (i : ℕ) + j →
        p.2.1 * Γ.hessian p.1 0 w w + p.2.2 * Γ.frame p.1 w i.castSucc ^ 2 < 0} := by
  obtain ⟨hF, -, hH⟩ := Γ.continuous_centreData
  have hC : IsClosed {z : (ExtSimplex l × ℝ × ℝ) × (Fin (n + 1) → ℝ) |
      z.2 ∈ Γ.negatives z.1.1 ∧ ∃ i : Fin (k + n), k + n ≤ (i : ℕ) + j ∧
        0 ≤ z.1.2.1 * Γ.hessian z.1.1 0 z.2 z.2 +
          z.1.2.2 * Γ.frame z.1.1 z.2 i.castSucc ^ 2} := by
    simp only [ofPred_and, ofPred_exists]
    refine ((Γ.isClosed_setOf_mem_negatives hj).preimage
      (continuous_fst.fst.prodMk continuous_snd)).inter ?_
    refine isClosed_iUnion_of_finite fun i ↦
      isClosed_const.inter (isClosed_le continuous_const ?_)
    exact (continuous_fst.snd.fst.mul (((hH.comp continuous_fst.fst).clm_apply
      continuous_snd).clm_apply continuous_snd)).add (continuous_fst.snd.snd.mul
        (((continuous_apply _).comp ((hF.comp continuous_fst.fst).clm_apply continuous_snd)).pow 2))
  convert CobordismGeneral.Generation.isOpen_setOf_forall_notMem
    (isCompact_sphere (0 : Fin (n + 1) → ℝ) 1) hC using 1
  refine Set.ext fun p ↦ ⟨fun h w hw ⟨hneg, i, hi, hle⟩ ↦
    (h w (ne_zero_of_mem_unit_sphere ⟨w, hw⟩) hneg i hi).not_ge hle, fun h w hw hneg i hi ↦ ?_⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  by_contra hle
  refine h (‖w‖⁻¹ • w) (by simp [norm_smul, hn.ne']) ⟨Submodule.smul_mem _ _ hneg, i, hi, ?_⟩
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  refine le_of_le_of_eq (mul_nonneg (sq_nonneg ‖w‖⁻¹) (not_lt.1 hle)) ?_
  ring

/-- The small scales form an open set. -/
theorem isOpen_setOf_other :
    IsOpen {p : ExtSimplex l × ℝ | ∀ (w : Fin (n + 1) → ℝ) (Y : ℝ), (w, Y) ≠ 0 → 0 ≤ Y →
      (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → |Γ.frame p.1 w r.castSucc| ≤ 3 * Y) →
        Γ.hessian p.1 0 w w ≤ 6 * Y ^ 2 → ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j →
          |p.2 * (Γ.frame p.1 w r.castSucc + Γ.restSlope 0 p.1 w r.castSucc)| < Y} := by
  obtain ⟨hF, hT, hH⟩ := Γ.continuous_centreData
  have hfw : ∀ r : Fin (k + n), Continuous fun z : (ExtSimplex l × ℝ) × ((Fin (n + 1) → ℝ) × ℝ) ↦
      Γ.frame z.1.1 z.2.1 r.castSucc := fun r ↦
    (continuous_apply _).comp ((hF.comp continuous_fst.fst).clm_apply continuous_snd.fst)
  have hC : IsClosed {z : (ExtSimplex l × ℝ) × ((Fin (n + 1) → ℝ) × ℝ) |
      0 ≤ z.2.2 ∧ (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j →
        |Γ.frame z.1.1 z.2.1 r.castSucc| ≤ 3 * z.2.2) ∧
      Γ.hessian z.1.1 0 z.2.1 z.2.1 ≤ 6 * z.2.2 ^ 2 ∧ ∃ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j ∧
        z.2.2 ≤ |z.1.2 * (Γ.frame z.1.1 z.2.1 r.castSucc +
          Γ.restSlope 0 z.1.1 z.2.1 r.castSucc)|} := by
    simp only [ofPred_and, ofPred_forall, ofPred_exists]
    refine (isClosed_le continuous_const continuous_snd.snd).inter (IsClosed.inter ?_
      (IsClosed.inter (isClosed_le (((hH.comp continuous_fst.fst).clm_apply
        continuous_snd.fst).clm_apply continuous_snd.fst)
          ((continuous_snd.snd.pow 2).const_mul 6)) ?_))
    · exact isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦
        isClosed_le (hfw r).abs (continuous_snd.snd.const_mul 3)
    · refine isClosed_iUnion_of_finite fun r ↦ (isClosed_iInter fun _ ↦ isClosed_const).inter
        (isClosed_le continuous_snd.snd
        (continuous_fst.snd.mul ((hfw r).add ?_)).abs)
      exact (continuous_apply _).comp ((hT.comp continuous_fst.fst).clm_apply continuous_snd.fst)
  convert CobordismGeneral.Generation.isOpen_setOf_forall_notMem
    (isCompact_sphere (0 : (Fin (n + 1) → ℝ) × ℝ) 1) hC using 1
  refine Set.ext fun p ↦ ⟨fun h v hv ⟨hY, hrows, hle, r, hr, hbad⟩ ↦
    (h v.1 v.2 (ne_zero_of_mem_unit_sphere ⟨v, hv⟩) hY hrows hle r hr).not_ge hbad,
    fun h w Y hne hY hrows hle r hr ↦ ?_⟩
  have hn : 0 < ‖(w, Y)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
  by_contra hbad
  refine h (‖(w, Y)‖⁻¹ • (w, Y))
    (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)])
    ⟨by simpa using mul_nonneg hn.le hY, fun r hr ↦ ?_, ?_, r, hr, ?_⟩
  · simp only [Prod.smul_mk, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos hn, mul_left_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hrows r hr) hn.le
  · simp only [Prod.smul_mk, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine (le_of_eq (mul_assoc _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left hle (mul_self_nonneg _)).trans_eq ?_)
    ring
  · simp only [Prod.smul_mk, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_add,
      mul_left_comm p.2, abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left (by simpa [abs_mul] using not_lt.1 hbad) hn.le

/-- **The ends form an open set.** -/
theorem isOpen_setOf_isMeetEnd (hj : j ≤ n) :
    IsOpen {p : ExtSimplex l × ℝ × ℝ | Γ.IsMeetEnd p.1 p.2} := by
  have h : {p : ExtSimplex l × ℝ × ℝ | Γ.IsMeetEnd p.1 p.2} =
      ({p | 1 < p.2.1} ∩ {p | 0 < p.2.2}) ∩
        ((fun p ↦ (p.1, p.2.1, (6 : ℝ))) ⁻¹' {p : ExtSimplex l × ℝ × ℝ | ∀ w, w ≠ 0 →
          w ∈ Γ.negatives p.1 → ∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j →
            p.2.1 * Γ.hessian p.1 0 w w + p.2.2 * Γ.frame p.1 w i.castSucc ^ 2 < 0} ∩
        (fun p ↦ (p.1, p.2.2)) ⁻¹' {p : ExtSimplex l × ℝ | ∀ (w : Fin (n + 1) → ℝ) (Y : ℝ),
          (w, Y) ≠ 0 → 0 ≤ Y → (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j →
            |Γ.frame p.1 w r.castSucc| ≤ 3 * Y) → Γ.hessian p.1 0 w w ≤ 6 * Y ^ 2 →
              ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j →
                |p.2 * (Γ.frame p.1 w r.castSucc + Γ.restSlope 0 p.1 w r.castSucc)| < Y}) :=
    Set.ext fun p ↦ ⟨fun h ↦ ⟨⟨h.one_lt, h.pos⟩, h.fold, h.other⟩,
      fun h ↦ ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
  rw [h]
  exact ((isOpen_lt continuous_const continuous_snd.fst).inter
    (isOpen_lt continuous_const continuous_snd.snd)).inter
      (((Γ.isOpen_setOf_fold hj).preimage (by fun_prop)).inter
        (Γ.isOpen_setOf_other.preimage (by fun_prop)))

/-- **The ends at a parameter form a convex set.** -/
theorem convex_setOf_isMeetEnd (s : ExtSimplex l) : Convex ℝ {q | Γ.IsMeetEnd s q} := by
  intro q hq q' hq' a b ha hb hab
  have hlin : ∀ x y : ℝ, (a * q.1 + b * q'.1) * x + y = a * (q.1 * x + y) + b * (q'.1 * x + y) :=
    fun x y ↦ by linear_combination -y * hab
  refine ⟨(convex_Ioi (1 : ℝ)) hq.one_lt hq'.one_lt ha hb hab,
    (convex_Ioi (0 : ℝ)) hq.pos hq'.pos ha hb hab, fun w hw hn i hi ↦ ?_,
    fun w Y hne hY hrows hle r hr ↦ ?_⟩
  · show (a * q.1 + b * q'.1) * _ + _ < 0
    rw [hlin]
    exact (convex_Iio (0 : ℝ)) (hq.fold w hw hn i hi) (hq'.fold w hw hn i hi) ha hb hab
  · show |(a * q.2 + b * q'.2) * _| < Y
    rw [add_mul, mul_assoc, mul_assoc]
    exact abs_lt.2 ((convex_Ioo (-Y) Y) (abs_lt.1 (hq.other w Y hne hY hrows hle r hr))
      (abs_lt.1 (hq'.other w Y hne hY hrows hle r hr)) ha hb hab)

/-- **There are ends.** -/
theorem exists_isMeetEnd (hj : j ≤ n) (s : ExtSimplex l) : ∃ q, Γ.IsMeetEnd s q := by
  obtain ⟨τ, hτ, hτh⟩ : ∃ τ : ℝ, 0 < τ ∧ ∀ w, w ≠ 0 → w ∈ Γ.negatives s → ∀ i : Fin (k + n),
      k + n ≤ (i : ℕ) + j →
        1 * Γ.hessian s 0 w w + τ * Γ.frame s w i.castSucc ^ 2 < 0 := by
    have h : ((fun τ : ℝ ↦ (s, (1 : ℝ), τ)) ⁻¹' _) ∈ 𝓝 (0 : ℝ) :=
      ((Γ.isOpen_setOf_fold hj).preimage (by fun_prop)).mem_nhds fun w hw hn i _ ↦ by
        rw [one_mul, zero_mul, add_zero]
        exact Γ.hessian_neg s 0 w hw hn
    exact ((Filter.nonempty_of_mem (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h)
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).imp fun τ hτ ↦ ⟨hτ.2, hτ.1⟩)
  obtain ⟨ε, hε, hεh⟩ : ∃ ε : ℝ, 0 < ε ∧ (s, ε) ∈ {p : ExtSimplex l × ℝ |
      ∀ (w : Fin (n + 1) → ℝ) (Y : ℝ), (w, Y) ≠ 0 → 0 ≤ Y →
        (∀ r : Fin (k + n), k + n ≤ (r : ℕ) + j → |Γ.frame p.1 w r.castSucc| ≤ 3 * Y) →
          Γ.hessian p.1 0 w w ≤ 6 * Y ^ 2 → ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j →
            |p.2 * (Γ.frame p.1 w r.castSucc + Γ.restSlope 0 p.1 w r.castSucc)| < Y} := by
    have h0 : (fun ε : ℝ ↦ (s, ε)) ⁻¹' _ ∈ 𝓝 (0 : ℝ) :=
      (Γ.isOpen_setOf_other.preimage (by fun_prop)).mem_nhds fun w Y hne hY hrows hle r _ ↦ by
        rw [zero_mul, abs_zero]
        refine hY.lt_of_ne fun e ↦ hne (Prod.ext ?_ e.symm)
        by_contra hw
        refine (Γ.hessian_pos s 0 w hw fun r hr ↦ ?_).not_ge
          (hle.trans_eq (by rw [← e]; ring))
        refine abs_nonpos_iff.1 ((hrows r ?_).trans_eq (by rw [← e, mul_zero]))
        by_contra h'
        rw [morseWeight_other hj h'] at hr
        linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact ((Filter.nonempty_of_mem (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h0)
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).imp fun ε hε ↦ ⟨hε.2, hε.1⟩)
  refine ⟨(6 / τ + 1, ε), lt_add_of_pos_left _ (by positivity), hε, fun w hw hn i hi ↦ ?_, hεh⟩
  have h := hτh w hw hn i hi
  have hH : Γ.hessian s 0 w w < 0 := Γ.hessian_neg s 0 w hw hn
  have h6 : 6 / τ * (1 * Γ.hessian s 0 w w + τ * Γ.frame s w i.castSucc ^ 2) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) h
  have e : 6 / τ * (τ * Γ.frame s w i.castSucc ^ 2) = 6 * Γ.frame s w i.castSucc ^ 2 := by
    field_simp
  rw [mul_add, e, one_mul] at h6
  linarith

/-- The ends over a map of vertices. -/
theorem isMeetEnd_spatial_iff (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) (q : ℝ × ℝ) :
    (Γ.spatial f).IsMeetEnd s q ↔ Γ.IsMeetEnd (ExtSimplex.map f s) q :=
  ⟨fun h ↦ ⟨h.one_lt, h.pos, h.fold, h.other⟩, fun h ↦ ⟨h.one_lt, h.pos, h.fold, h.other⟩⟩

end TangleGeneral.Higher.SaddleGraph

end
