import Canon.CobordismGeneral.Generation.Proofs.Slopes.Open
import Canon.TangleGeneral.Higher.Proofs.Meets.MatchedMarkPath
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotEnds
import Canon.TangleGeneral.Higher.Proofs.Meets.SlotMark

/-!
# Scales at the saddles of a slot in a meet

The marks at the centres of the saddles of a slot in a meet with the identity are matched in it
with the rows at the centres.  For these rows the scales of the coordinates whose scaled planes
stay matched after every matrix of the meet form an open convex set which the weights of the marks
meet.  So over natural saddle graphs such scales can be chosen smoothly.

## Main definitions

* `TangleGeneral.Higher.SlotSaddles.weightMargins`: the scales.

## Main results

* `TangleGeneral.Higher.isOpen_setOf_isSlopeForm`: positive pairings on cones are open.
* `TangleGeneral.Higher.SlotSaddles.isMeetMark_centreRows`: **the marks with the rows.**
* `TangleGeneral.Higher.isMatchedForm_slotScale`: what is chosen.
-/

open CategoryTheory Opposite Matrix Set Metric HigherBord HigherTangle
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Continuous
open TangleGeneral.Generation (OffBoundary)
open scoped ContDiff

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **Positivity of a pairing where a form is not positive is open.** -/
theorem isOpen_setOf_isSlopeForm {X : Type*} [TopologicalSpace X] {d j : ℕ}
    {R B : X → Matrix (Fin j) (Fin d) ℝ} {H : X → Matrix (Fin d) (Fin d) ℝ}
    (hR : Continuous R) (hB : Continuous B) (hH : Continuous H) :
    IsOpen {x | IsSlopeForm (R x) (B x) (H x)} := by
  have hC : IsClosed {z : X × (Fin d → ℝ) | z.2 ⬝ᵥ H z.1 *ᵥ z.2 ≤ 0 ∧
      (R z.1 *ᵥ z.2) ⬝ᵥ (B z.1 *ᵥ z.2) ≤ 0} := by
    simp only [ofPred_and]
    exact (isClosed_le (continuous_snd.dotProduct
        ((hH.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const).inter
      (isClosed_le (((hR.comp continuous_fst).matrix_mulVec continuous_snd).dotProduct
        ((hB.comp continuous_fst).matrix_mulVec continuous_snd)) continuous_const)
  convert CobordismGeneral.Generation.isOpen_setOf_forall_notMem
    (isCompact_sphere (0 : Fin d → ℝ) 1) hC using 1
  refine Set.ext fun x ↦ ⟨fun h u hu ⟨hle, hR'⟩ ↦
    (h u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩) hle).not_ge hR', fun h u hu hle ↦ ?_⟩
  have hc : 0 < ‖u‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hu)
  by_contra hR'
  refine h (‖u‖⁻¹ • u) (by simp [norm_smul, (norm_pos_iff.2 hu).ne']) ⟨?_, ?_⟩
  · simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (mul_nonpos_of_nonneg_of_nonpos hc.le hle)
  · simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le
      (mul_nonpos_of_nonneg_of_nonpos hc.le (not_lt.1 hR'))

variable {k n j : ℕ}

/-- Scales are the exponentials of halves of twice their logarithms. -/
theorem scaledMeetRows_two_log (hj : j ≤ n) (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    {e : Fin (k + (n + 1)) → ℝ} (he : ∀ a, 0 < e a)
    (L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ) :
    scaledMeetRows hj g (fun a ↦ 2 * Real.log (e a)) L =
      lastRows (g * (diagonal (fun r : Fin (k + n) ↦ e r.castSucc) *
        L.submatrix Fin.castSucc id)) hj := by
  simp [scaledMeetRows, Real.exp_log (he _)]

namespace SlotSaddles

variable {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a : Finset ℕ}
  {h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) (filtrationCondition k n j)}
  {hle : ∀ {U e v}, (filtrationCondition k n j).Good U e v →
    (middleMeet k n g j a).Good U e v}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle j t} (S : SlotSaddles q) (hj : j ≤ n)
  (hone : ∃ i : a, g i = 1)

/-- The mark at the centre of a saddle. -/
abbrev centreMark {L : SimplexCategoryᵒᵖ} (y : Y.obj L) :
    C(ExtSimplex L.unop.len, Mark k n) :=
  slotMark h₀ hle (hj.trans n.le_succ) t (q.app L y)

/-- The rows at the centre of a saddle. -/
abbrev slotRows {L : SimplexCategoryᵒᵖ} (y : Y.obj L) :
    ExtSimplex L.unop.len → Matrix (Fin j) (Fin (n + 1)) ℝ :=
  (S.graph y).centreRows hj (centreMark (q := q) hj y)

include hone

/-- **The marks are matched in the meet with the rows at the centres.** -/
theorem isMeetMark_centreRows {L : SimplexCategoryᵒᵖ} (y : Y.obj L) (s : ExtSimplex L.unop.len) :
    IsMeetMark hj (fun i : a ↦ g i) (S.slotRows hj y s) ((S.graph y).hessianMatrix s)
      ((S.graph y).planeMatrix s + (S.graph y).tiltMatrix s) (centreMark (q := q) hj y s) := by
  obtain ⟨i, hi⟩ := hone
  have : Nonempty a := ⟨i⟩
  obtain ⟨β, hβ⟩ := (S.graph y).exists_isMeetMark_slotMark t hj (q.app L y) (S.isLift y)
    (S.centre_eq y) s
  have hat : (S.graph y).IsMatchedAt hj (centreMark (q := q) hj y) s β := by
    have h := hβ.isMatchedMark hi
    rwa [(S.graph y).lastRows_planeMatrix_add_tiltMatrix] at h
  rw [show S.slotRows hj y s = β from
    ((S.graph y).isMatchedMark_centreRows hj _ ⟨β, hat⟩).rows_unique
    ((S.graph y).coordMatrix_mul_tangent s) hat]
  exact hβ

/-- The rows at the centres are continuous. -/
theorem continuous_slotRows {L : SimplexCategoryᵒᵖ} (y : Y.obj L) :
    Continuous (S.slotRows hj y) := by
  obtain ⟨i, hi⟩ := hone
  refine (S.graph y).continuous_centreRows hj _ (map_continuous _) fun s ↦
    ⟨S.slotRows hj y s, ?_⟩
  have h := (S.isMeetMark_centreRows hj ⟨i, hi⟩ y s).isMatchedMark hi
  rwa [(S.graph y).lastRows_planeMatrix_add_tiltMatrix] at h

omit hone in
/-- They pull back. -/
theorem slotRows_map {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (y : Y.obj L) :
    S.slotRows hj (Y.map f y) = S.slotRows hj y ∘ ExtSimplex.map f.unop.toOrderHom := by
  rw [slotRows, slotRows, centreMark, NatTrans.naturality_apply q f y, slotMark_map, S.graph_map]
  exact SaddleGraph.centreRows_spatial (S.graph y) hj _ _

/-- **The scales** with which the planes at the centres stay matched with the rows after every
matrix of the meet. -/
def weightMargins : SmoothMargins Y (Fin (k + (n + 1)) → ℝ) where
  Allows _ y s e := (∀ b, 0 < e b) ∧ ∀ i : a, IsMatchedForm
    (scaledMeetRows hj (g i) (fun b ↦ 2 * Real.log (e b))
      ((S.graph y).planeMatrix s + (S.graph y).tiltMatrix s))
    (S.slotRows hj y s) ((S.graph y).hessianMatrix s)
  map_iff _ _ f y s e := by
    rw [S.slotRows_map, S.graph_map]
    exact Iff.rfl
  isOpen L y := by
    set Γ := S.graph y
    have hs : ∀ s i, IsMatchedForm _ (S.slotRows hj y s) (Γ.hessianMatrix s) := fun s i ↦
      (S.isMeetMark_centreRows hj hone y s i).isMatchedForm
    have he : {p : ExtSimplex L.unop.len × (Fin (k + (n + 1)) → ℝ) | (∀ b, 0 < p.2 b) ∧
        ∀ i : a, IsMatchedForm (scaledMeetRows hj (g i) (fun b ↦ 2 * Real.log (p.2 b))
          (Γ.planeMatrix p.1 + Γ.tiltMatrix p.1)) (S.slotRows hj y p.1) (Γ.hessianMatrix p.1)} =
        {p | ∀ b, 0 < p.2 b} ∩ ⋂ i : a, {p | IsSlopeForm (lastRows (g i *
          (diagonal (fun r : Fin (k + n) ↦ p.2 r.castSucc) *
            (Γ.planeMatrix p.1 + Γ.tiltMatrix p.1).submatrix Fin.castSucc id)) hj)
          (S.slotRows hj y p.1) (Γ.hessianMatrix p.1)} := by
      ext p
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      refine and_congr_right fun hp ↦ forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [← scaledMeetRows_two_log hj _ hp]
        exact h.slope
      · rw [scaledMeetRows_two_log hj _ hp]
        exact ⟨(hs p.1 i).symm, h, (hs p.1 i).exists_neg⟩
    rw [he]
    have hpos : IsOpen {p : ExtSimplex L.unop.len × (Fin (k + (n + 1)) → ℝ) | ∀ b, 0 < p.2 b} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun b ↦ isOpen_lt continuous_const (by fun_prop)
    refine hpos.inter (isOpen_iInter_of_finite fun i ↦
        isOpen_setOf_isSlopeForm ?_ ((S.continuous_slotRows hj hone y).comp continuous_fst)
          ((SaddleGraph.continuous_entries (M := Γ.hessianMatrix) fun _ _ ↦
            ((Γ.contDiff_hessian_zero.clm_apply contDiff_const).clm_apply contDiff_const :)).comp
              continuous_fst))
    have hL : Continuous fun s ↦ Γ.planeMatrix s + Γ.tiltMatrix s :=
      (SaddleGraph.continuous_entries Γ.contDiff_planeMatrix).add
        (SaddleGraph.continuous_entries (M := Γ.tiltMatrix) fun i _ ↦ by
          simp only [SaddleGraph.tiltMatrix, LinearMap.toMatrix'_apply]
          exact (contDiff_pi.1 (Γ.contDiff_restSlope_zero.clm_apply contDiff_const) i :))
    refine Continuous.matrix_submatrix (continuous_const.matrix_mul ?_) _ _
    have hd : Continuous fun p : ExtSimplex L.unop.len × (Fin (k + (n + 1)) → ℝ) ↦
        diagonal fun r : Fin (k + n) ↦ p.2 r.castSucc :=
      Continuous.matrix_diagonal
        (continuous_pi fun r ↦ (continuous_apply r.castSucc).comp continuous_snd)
    have hsub : Continuous fun p : ExtSimplex L.unop.len × (Fin (k + (n + 1)) → ℝ) ↦
        (Γ.planeMatrix p.1 + Γ.tiltMatrix p.1).submatrix (Fin.castSucc (n := k + n)) id :=
      Continuous.matrix_submatrix (A := fun p : ExtSimplex L.unop.len × (Fin (k + (n + 1)) → ℝ) ↦
        Γ.planeMatrix p.1 + Γ.tiltMatrix p.1) (hL.comp continuous_fst) _ _
    exact hd.matrix_mul hsub
  convex L y s := by
    intro e he e' he' u v hu hv huv
    obtain rfl : u = 1 - v := by linarith
    have hpos : ∀ b, 0 < ((1 - v) • e + v • e') b := fun b ↦
      (convex_Ioi (0 : ℝ)) (he.1 b) (he'.1 b) hu hv huv
    refine ⟨hpos, fun i ↦ ?_⟩
    rw [scaledMeetRows_two_log hj _ hpos]
    have h := (he.2 i).lineSlope (he'.2 i) (t := v) ⟨hv, by linarith⟩
    rw [scaledMeetRows_two_log hj _ he.1, scaledMeetRows_two_log hj _ he'.1] at h
    have e₀ : diagonal (fun r : Fin (k + n) ↦ ((1 - v) • e + v • e') r.castSucc) =
        (1 - v) • diagonal (fun r : Fin (k + n) ↦ e r.castSucc) +
          v • diagonal (fun r : Fin (k + n) ↦ e' r.castSucc) := by
      rw [← diagonal_smul, ← diagonal_smul, diagonal_add]
      rfl
    rw [e₀]
    convert h using 1
    generalize (S.graph y).planeMatrix s + (S.graph y).tiltMatrix s = M
    simp only [lastRows, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.submatrix_add, Matrix.submatrix_smul, Pi.add_apply, Pi.smul_apply]
  exists_allows L y s :=
    ⟨fun b ↦ Real.exp ((centreMark (q := q) hj y s).2.2 b / 2), fun _ ↦ Real.exp_pos _, fun i ↦ by
      have h := (S.isMeetMark_centreRows hj hone y s i).isMatchedForm
      rwa [show (fun b ↦ 2 * Real.log (Real.exp ((centreMark (q := q) hj y s).2.2 b / 2))) =
        (centreMark (q := q) hj y s).2.2 from funext fun b ↦ by simp [mul_div_cancel₀]]⟩

end SlotSaddles

section Chosen

variable {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a : Finset ℕ}
  {h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) (filtrationCondition k n j)}
  {hle : ∀ {U e v}, (filtrationCondition k n j).Good U e v →
    (middleMeet k n g j a).Good U e v}
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J}
  {Y : SSet.{0}} {q : Y ⟶ morseSlot h₀ hle j t} {S : SlotSaddles q} {hj : j ≤ n}
  {hone : ∃ i : a, g i = 1} {L : SimplexCategoryᵒᵖ}
  (u : (S.weightMargins hj hone).marked.obj L)

/-- The chosen scales. -/
abbrev slotScale : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ :=
  u.1.2

/-- They are positive. -/
theorem slotScale_pos (s : ExtSimplex L.unop.len) (b : Fin (k + (n + 1))) :
    0 < slotScale u s b :=
  (u.2.2 s).1 b

/-- **The planes so scaled are matched with the rows at the centres.** -/
theorem isMatchedForm_slotScale (s : ExtSimplex L.unop.len) (i : a) :
    IsMatchedForm (scaledMeetRows hj (g i) (fun b ↦ 2 * Real.log (slotScale u s b))
        ((S.graph u.1.1).planeMatrix s + (S.graph u.1.1).tiltMatrix s))
      (S.slotRows hj u.1.1 s) ((S.graph u.1.1).hessianMatrix s) :=
  (u.2.2 s).2 i

end Chosen

end TangleGeneral.Higher

end
