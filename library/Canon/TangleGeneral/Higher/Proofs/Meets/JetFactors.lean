import Canon.CobordismGeneral.Generation.Proofs.Slopes.Open
import Canon.TangleGeneral.Higher.Proofs.Meets.JetForms

/-!
# Stretches of jets in a meet

Over positive factors and a form matched in a meet with a frame, the factors off the rows
and a factor of the form which make a jet form a convex set.  It holds a jet's own values, and its
part with factor of the form above one is open and meets every matched triple, so values are chosen
continuously.

## Main definitions

* `TangleGeneral.Higher.jetFactors j r lam`: factors on and off the rows, put together.
* `TangleGeneral.Higher.IsJetStretch j q lc`: the values which make a jet.

## Main results

* `TangleGeneral.Higher.convex_setOf_isJetStretch`: they are convex.
* `TangleGeneral.Higher.IsJetStretch.isMeetJet`, `IsMeetJet.isJetStretch`: jets and stretches.
* `TangleGeneral.Higher.isOpen_setOf_isMeetJet`: jets form an open set.
* `TangleGeneral.Higher.exists_continuous_jetStretch`: a continuous choice.
-/

open Matrix Set Function Filter
open scoped Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {ι : Type*}

/-- The factors on the rows and those off them, put together. -/
def jetFactors (j : ℕ) (r lam : Fin (k + n) → ℝ) (i : Fin (k + n)) : ℝ :=
  if k + n ≤ (i : ℕ) + j then r i else lam i

/-- **Stretches of jets**: factors off the rows and a factor of the form with which a frame, the
factors on its rows and a form meet the two conditions of a jet. -/
structure IsJetStretch (j : ℕ) (q : JetData k n) (lc : (Fin (k + n) → ℝ) × ℝ) : Prop where
  /-- The factors off the rows are positive. -/
  pos : ∀ i : Fin (k + n), ¬ k + n ≤ (i : ℕ) + j → 0 < lc.1 i
  /-- The factor of the form is at least one. -/
  one_le : 1 ≤ lc.2
  /-- With this factor the folds fall with the squares of the rows. -/
  fold : ∀ v, v ≠ 0 →
    (∀ z, (∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j → q.1 z i = 0) →
      v ⬝ᵥ formMatrixOf q.2.2 *ᵥ z = 0) →
    ∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j →
      lc.2 * (v ⬝ᵥ formMatrixOf q.2.2 *ᵥ v) + 6 * (q.2.1 i * q.1 v i) ^ 2 < 0
  /-- Low vectors over narrow rows are narrow off them. -/
  other : ∀ (v : Fin (n + 1) → ℝ) (Y : ℝ), (v, Y) ≠ 0 → 0 ≤ Y →
    (∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j → |q.2.1 i * q.1 v i| ≤ 3 * Y) →
      v ⬝ᵥ formMatrixOf q.2.2 *ᵥ v ≤ 6 * Y ^ 2 →
        ∀ i : Fin (k + n), ¬ k + n ≤ (i : ℕ) + j → |lc.1 i * q.1 v i| < Y

/-- **The stretches of a triple form a convex set.** -/
theorem convex_setOf_isJetStretch (j : ℕ) (q : JetData k n) :
    Convex ℝ {lc | IsJetStretch j q lc} := by
  intro x hx y hy a b ha hb hab
  have hlin : ∀ s t : ℝ, (a * x.2 + b * y.2) * s + t = a * (x.2 * s + t) + b * (y.2 * s + t) :=
    fun s t ↦ by linear_combination -t * hab
  refine ⟨fun i hi ↦ (convex_Ioi (0 : ℝ)) (hx.pos i hi) (hy.pos i hi) ha hb hab,
    (convex_Ici (1 : ℝ)) hx.one_le hy.one_le ha hb hab, fun v hv hn i hi ↦ ?_,
    fun v Y hne hY hrows hle i hi ↦ ?_⟩
  · change (a * x.2 + b * y.2) * _ + _ < 0
    rw [hlin]
    exact (convex_Iio (0 : ℝ)) (hx.fold v hv hn i hi) (hy.fold v hv hn i hi) ha hb hab
  · change |(a * x.1 i + b * y.1 i) * _| < Y
    rw [add_mul, mul_assoc, mul_assoc]
    exact abs_lt.2 ((convex_Ioo (-Y) Y) (abs_lt.1 (hx.other v Y hne hY hrows hle i hi))
      (abs_lt.1 (hy.other v Y hne hY hrows hle i hi)) ha hb hab)

variable {hj : j ≤ n} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}

/-- **A jet is stretched by its own factors off the rows and by one.** -/
theorem IsMeetJet.isJetStretch {q : JetData k n} (h : IsMeetJet hj g q) :
    IsJetStretch j q (q.2.1, 1) :=
  ⟨fun i _ ↦ h.pos i, le_rfl, fun v hv hn i hi ↦ by simpa using h.fold v hv hn i hi, h.other⟩

/-- **A stretched matched triple is a jet.** -/
theorem IsJetStretch.isMeetJet {q : JetData k n} {lc : (Fin (k + n) → ℝ) × ℝ}
    (h : IsJetStretch j q lc) (hr : ∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j → 0 < q.2.1 i)
    (hm : ∃ β, ∀ i, IsMatchedForm (jetRows hj (g i) q.1) β (formMatrixOf q.2.2)) :
    IsMeetJet hj g (q.1, jetFactors j q.2.1 lc.1, lc.2 • q.2.2) := by
  have hc : 0 < lc.2 := one_pos.trans_le h.one_le
  have hval : ∀ u z, u ⬝ᵥ formMatrixOf (lc.2 • q.2.2) *ᵥ z =
      lc.2 * (u ⬝ᵥ formMatrixOf q.2.2 *ᵥ z) := fun u z ↦ by
    rw [formMatrixOf_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨fun i ↦ ?_, ?_, fun v hv hn i hi ↦ ?_, fun v Y hne hY hrows hle i hi ↦ ?_⟩
  · simp only [jetFactors]
    split_ifs with hi
    exacts [hr i hi, h.pos i hi]
  · obtain ⟨β, hβ⟩ := hm
    refine ⟨β, fun i ↦ ?_⟩
    simpa [formMatrixOf_smul] using
      (hβ i).smul_congr (B := 1) (by simp) hc
  · simp only [jetFactors, if_pos hi, hval]
    exact h.fold v hv (fun z hz ↦ by simpa [hval, hc.ne'] using hn z hz) i hi
  · simp only [jetFactors, if_neg hi]
    refine h.other v Y hne hY (fun i' hi' ↦ ?_) ?_ i hi
    · simpa [jetFactors, if_pos hi'] using hrows i' hi'
    · rw [hval] at hle
      rcases le_or_gt (v ⬝ᵥ formMatrixOf q.2.2 *ᵥ v) 0 with h0 | h0
      · exact h0.trans (by positivity)
      · exact le_trans (le_mul_of_one_le_left h0.le h.one_le) hle

/-- The rows of a frame vanish on a vector where its values on the row coordinates do. -/
theorem jetRows_one_mulVec_eq_zero_iff (hj : j ≤ n)
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (z : Fin (n + 1) → ℝ) :
    jetRows hj 1 D *ᵥ z = 0 ↔ ∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j → D z i = 0 := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have := congrFun h ⟨(i : ℕ) + j - (k + n), by omega⟩
    rw [jetRows_one_mulVec] at this
    convert this using 2
    · exact Fin.ext (by simp; omega)
    · rfl
  · rw [jetRows_one_mulVec]
    exact h _ (by simp; omega)

/-- **The orthogonal of the vectors without rows** is fixed by the projection to it. -/
theorem orth_rows_iff_negProjection {D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : IsMatchedForm (jetRows hj 1 D) (jetRows hj 1 D) H) (v : Fin (n + 1) → ℝ) :
    (∀ z, (∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j → D z i = 0) → v ⬝ᵥ H *ᵥ z = 0) ↔
      negProjection (jetRows hj 1 D) H *ᵥ v = v := by
  refine ⟨fun hv ↦ ?_, fun e z hz ↦ ?_⟩
  · set w := negProjection (jetRows hj 1 D) H *ᵥ v
    have hd : jetRows hj 1 D *ᵥ (v - w) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, h.mul_negProjection, sub_self]
    by_contra hne
    have hpos := h.pos_of_mulVec_eq_zero hd (sub_ne_zero.2 (Ne.symm hne))
    have h1 := h.orth_negProjection v (v - w) hd
    have h2 := hv (v - w) ((jetRows_one_mulVec_eq_zero_iff hj D _).1 hd)
    rw [h.dotProduct_comm_mulVec] at h2
    rw [mulVec_sub, dotProduct_sub, h1, h2, sub_zero] at hpos
    exact hpos.false
  · rw [h.dotProduct_comm_mulVec, ← e]
    exact h.orth_negProjection v z ((jetRows_one_mulVec_eq_zero_iff hj D z).2 hz)

variable (hone : ∃ i, g i = 1)

include hone in
/-- The form of a matched triple is matched with the rows of its frame. -/
theorem isMatchedForm_jetRows_one (q : matchedData hj g) :
    IsMatchedForm (jetRows hj 1 q.1.1) (jetRows hj 1 q.1.1) (formMatrixOf q.1.2.2) := by
  obtain ⟨β, hβ⟩ := q.2.2
  obtain ⟨i, hi⟩ := hone
  have hb := hi ▸ hβ i
  simpa using hb.lineRows (t := 1) (right_mem_Icc.2 zero_le_one)

include hone in
/-- The projection to the orthogonal is continuous over the matched triples. -/
theorem continuous_negProjection_jetRows :
    Continuous fun q : matchedData hj g ↦
      negProjection (jetRows hj 1 q.1.1) (formMatrixOf q.1.2.2) := by
  obtain ⟨hM, hR⟩ := continuous_formMatrixOf_jetRows (k := k) hj
  have hR' : Continuous fun q : matchedData hj g ↦ jetRows hj 1 q.1.1 :=
    (hR 1).comp (continuous_fst.comp continuous_subtype_val)
  exact (continuous_negDuals hR'
    (hM.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
      (isMatchedForm_jetRows_one hone)).1.matrix_mul hR'

/-- The values of a frame, of its factors and of the form along a vector move continuously. -/
theorem continuous_triple_values {Z : Type*} [TopologicalSpace Z] {p : Z → matchedData hj g}
    {v : Z → Fin (n + 1) → ℝ} (hp : Continuous p) (hv : Continuous v) (i : Fin (k + n)) :
    (Continuous fun z ↦ (p z).1.1 (v z) i) ∧ (Continuous fun z ↦ (p z).1.2.1 i) ∧
      Continuous fun z ↦ v z ⬝ᵥ formMatrixOf (p z).1.2.2 *ᵥ v z := by
  have h0 : Continuous fun z ↦ (p z).1 := continuous_subtype_val.comp hp
  refine ⟨(continuous_apply i).comp ((continuous_fst.comp h0).clm_apply hv),
    (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp h0)),
    hv.dotProduct (Continuous.matrix_mulVec ?_ hv)⟩
  exact (continuous_formMatrixOf_jetRows (k := k) hj).1.comp
    (continuous_snd.comp (continuous_snd.comp h0))

include hone in
/-- The factors which make the folds fall form an open set. -/
theorem isOpen_setOf_jetFold :
    IsOpen {z : matchedData hj g × ℝ × ℝ | ∀ v, v ≠ 0 →
      negProjection (jetRows hj 1 z.1.1.1) (formMatrixOf z.1.1.2.2) *ᵥ v = v →
      ∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j →
        z.2.1 * (v ⬝ᵥ formMatrixOf z.1.1.2.2 *ᵥ v) +
          z.2.2 * (z.1.1.2.1 i * z.1.1.1 v i) ^ 2 < 0} := by
  have hval := fun i ↦ continuous_triple_values (Z := (matchedData hj g × ℝ × ℝ) ×
    (Fin (n + 1) → ℝ)) (p := fun y ↦ y.1.1) (v := Prod.snd) (by fun_prop) continuous_snd i
  have hP : Continuous fun y : (matchedData hj g × ℝ × ℝ) × (Fin (n + 1) → ℝ) ↦
      negProjection (jetRows hj 1 y.1.1.1.1) (formMatrixOf y.1.1.1.2.2) *ᵥ y.2 :=
    ((continuous_negProjection_jetRows hone).comp continuous_fst.fst).matrix_mulVec continuous_snd
  have hC : IsClosed {y : (matchedData hj g × ℝ × ℝ) × (Fin (n + 1) → ℝ) |
      negProjection (jetRows hj 1 y.1.1.1.1) (formMatrixOf y.1.1.1.2.2) *ᵥ y.2 = y.2 ∧
      ∃ i : Fin (k + n), k + n ≤ (i : ℕ) + j ∧
        0 ≤ y.1.2.1 * (y.2 ⬝ᵥ formMatrixOf y.1.1.1.2.2 *ᵥ y.2) +
          y.1.2.2 * (y.1.1.1.2.1 i * y.1.1.1.1 y.2 i) ^ 2} := by
    simp only [ofPred_and, ofPred_exists]
    refine (isClosed_eq hP continuous_snd).inter ?_
    exact isClosed_iUnion_of_finite fun i ↦ isClosed_const.inter (isClosed_le continuous_const
      ((continuous_fst.snd.fst.mul (hval i).2.2).add
        (continuous_fst.snd.snd.mul (((hval i).2.1.mul (hval i).1).pow 2))))
  convert CobordismGeneral.Generation.isOpen_setOf_forall_notMem
    (isCompact_sphere (0 : Fin (n + 1) → ℝ) 1) hC using 1
  refine Set.ext fun p ↦ ⟨fun h v hv ⟨he, i, hi, hle⟩ ↦
    (h v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩) he i hi).not_ge hle, fun h v hv he i hi ↦ ?_⟩
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  by_contra hle
  refine h (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
    ⟨by simp [mulVec_smul, he], i, hi, ?_⟩
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, map_smul, Pi.smul_apply, smul_eq_mul]
  refine le_of_le_of_eq (mul_nonneg (sq_nonneg ‖v‖⁻¹) (not_lt.1 hle)) ?_
  ring

/-- The factors which make low vectors narrow form an open set. -/
theorem isOpen_setOf_jetOther :
    IsOpen {z : matchedData hj g × (Fin (k + n) → ℝ) | ∀ (v : Fin (n + 1) → ℝ) (Y : ℝ),
      (v, Y) ≠ 0 → 0 ≤ Y →
      (∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j → |z.1.1.2.1 i * z.1.1.1 v i| ≤ 3 * Y) →
        v ⬝ᵥ formMatrixOf z.1.1.2.2 *ᵥ v ≤ 6 * Y ^ 2 →
          ∀ i : Fin (k + n), ¬ k + n ≤ (i : ℕ) + j → |z.2 i * z.1.1.1 v i| < Y} := by
  have hval := fun i ↦ continuous_triple_values (Z := (matchedData hj g × (Fin (k + n) → ℝ)) ×
    ((Fin (n + 1) → ℝ) × ℝ)) (p := fun y ↦ y.1.1) (v := fun y ↦ y.2.1)
    (by fun_prop) (by fun_prop) i
  have hq : Continuous fun y : (matchedData hj g × (Fin (k + n) → ℝ)) ×
      ((Fin (n + 1) → ℝ) × ℝ) ↦ y.2.1 ⬝ᵥ formMatrixOf y.1.1.1.2.2 *ᵥ y.2.1 :=
    continuous_snd.fst.dotProduct ((((continuous_formMatrixOf_jetRows (k := k) hj).1.comp
      (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_fst.fst)))).matrix_mulVec continuous_snd.fst))
  have hC : IsClosed {y : (matchedData hj g × (Fin (k + n) → ℝ)) × ((Fin (n + 1) → ℝ) × ℝ) |
      0 ≤ y.2.2 ∧ (∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j →
        |y.1.1.1.2.1 i * y.1.1.1.1 y.2.1 i| ≤ 3 * y.2.2) ∧
      y.2.1 ⬝ᵥ formMatrixOf y.1.1.1.2.2 *ᵥ y.2.1 ≤ 6 * y.2.2 ^ 2 ∧
      ∃ i : Fin (k + n), ¬ k + n ≤ (i : ℕ) + j ∧
        y.2.2 ≤ |y.1.2 i * y.1.1.1.1 y.2.1 i|} := by
    simp only [ofPred_and, ofPred_forall, ofPred_exists]
    refine (isClosed_le continuous_const continuous_snd.snd).inter (IsClosed.inter ?_
      (IsClosed.inter (isClosed_le hq ((continuous_snd.snd.pow 2).const_mul 6)) ?_))
    · exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_le ((hval i).2.1.mul (hval i).1).abs (continuous_snd.snd.const_mul 3)
    · exact isClosed_iUnion_of_finite fun i ↦ (isClosed_iInter fun _ ↦ isClosed_const).inter
        (isClosed_le continuous_snd.snd
          (((continuous_apply i).comp continuous_fst.snd).mul (hval i).1).abs)
  convert CobordismGeneral.Generation.isOpen_setOf_forall_notMem
    (isCompact_sphere (0 : (Fin (n + 1) → ℝ) × ℝ) 1) hC using 1
  refine Set.ext fun p ↦ ⟨fun h y hy ⟨hY, hrows, hle, i, hi, hbad⟩ ↦
    (h y.1 y.2 (ne_zero_of_mem_unit_sphere ⟨y, hy⟩) hY hrows hle i hi).not_ge hbad,
    fun h v Y hne hY hrows hle i hi ↦ ?_⟩
  have hn : 0 < ‖(v, Y)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
  by_contra hbad
  refine h (‖(v, Y)‖⁻¹ • (v, Y))
    (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)])
    ⟨by simpa using mul_nonneg hn.le hY, fun i hi ↦ ?_, ?_, i, hi, ?_⟩
  · simp only [Prod.smul_mk, map_smul, Pi.smul_apply, smul_eq_mul,
      mul_left_comm (p.1.1.2.1 i), abs_mul, abs_of_pos hn, mul_left_comm (3 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by simpa [abs_mul] using hrows i hi) hn.le
  · simp only [Prod.smul_mk, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    refine (le_of_eq (mul_assoc _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left hle (mul_self_nonneg _)).trans_eq ?_)
    ring
  · simp only [Prod.smul_mk, map_smul, Pi.smul_apply, smul_eq_mul,
      mul_left_comm (p.2 i), abs_mul, abs_of_pos hn]
    exact mul_le_mul_of_nonneg_left (by simpa [abs_mul] using not_lt.1 hbad) hn.le

include hone in
/-- **The stretches with factor of the form above one form an open set.** -/
theorem isOpen_setOf_isJetStretch :
    IsOpen {z : matchedData hj g × (Fin (k + n) → ℝ) × ℝ |
      IsJetStretch j z.1.1 z.2 ∧ 1 < z.2.2} := by
  have h : {z : matchedData hj g × (Fin (k + n) → ℝ) × ℝ |
      IsJetStretch j z.1.1 z.2 ∧ 1 < z.2.2} =
      ((⋂ i : Fin (k + n), {z | k + n ≤ (i : ℕ) + j ∨ 0 < z.2.1 i}) ∩ {z | 1 < z.2.2}) ∩
        ((fun z ↦ (z.1, z.2.2, (6 : ℝ))) ⁻¹' {z : matchedData hj g × ℝ × ℝ | ∀ v, v ≠ 0 →
          negProjection (jetRows hj 1 z.1.1.1) (formMatrixOf z.1.1.2.2) *ᵥ v = v →
          ∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j →
            z.2.1 * (v ⬝ᵥ formMatrixOf z.1.1.2.2 *ᵥ v) +
              z.2.2 * (z.1.1.2.1 i * z.1.1.1 v i) ^ 2 < 0} ∩
        (fun z ↦ (z.1, z.2.1)) ⁻¹' {z : matchedData hj g × (Fin (k + n) → ℝ) |
          ∀ (v : Fin (n + 1) → ℝ) (Y : ℝ), (v, Y) ≠ 0 → 0 ≤ Y →
          (∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j → |z.1.1.2.1 i * z.1.1.1 v i| ≤ 3 * Y) →
            v ⬝ᵥ formMatrixOf z.1.1.2.2 *ᵥ v ≤ 6 * Y ^ 2 →
              ∀ i : Fin (k + n), ¬ k + n ≤ (i : ℕ) + j → |z.2 i * z.1.1.1 v i| < Y}) := by
    refine Set.ext fun z ↦ ⟨fun ⟨hz, h1⟩ ↦ ⟨⟨mem_iInter.2 fun i ↦
      (em _).imp_right (hz.pos i), h1⟩, fun v hv he i hi ↦ hz.fold v hv
        ((orth_rows_iff_negProjection (isMatchedForm_jetRows_one hone z.1) v).2 he) i hi,
      hz.other⟩, fun ⟨⟨hp, h1⟩, hf, ho⟩ ↦ ⟨⟨fun i hi ↦ (mem_iInter.1 hp i).resolve_left hi,
        le_of_lt h1, fun v hv hn i hi ↦ hf v hv
          ((orth_rows_iff_negProjection (isMatchedForm_jetRows_one hone z.1) v).1 hn) i hi,
        ho⟩, h1⟩⟩
  rw [h]
  refine ((isOpen_iInter_of_finite fun i ↦ ?_).inter
    (isOpen_lt continuous_const continuous_snd.snd)).inter
      (((isOpen_setOf_jetFold hone).preimage (by fun_prop)).inter
        (isOpen_setOf_jetOther.preimage (by fun_prop)))
  simp only [ofPred_or]
  exact isOpen_const.union (isOpen_lt continuous_const
    ((continuous_apply i).comp continuous_snd.fst))

include hone in
/-- **The jets of a meet form an open set.** -/
theorem isOpen_setOf_isMeetJet [Finite ι] : IsOpen {q : JetData k n | IsMeetJet hj g q} := by
  have hQ : IsOpen (matchedData hj g) := by
    rw [show matchedData hj g = (⋂ r, {q : JetData k n | 0 < q.2.1 r}) ∩
        ⋃ β, {q : JetData k n | ∀ i, IsMatchedForm (jetRows hj (g i) q.1) β
          (formMatrixOf q.2.2)} by ext q; simp [matchedData]]
    exact (isOpen_iInter_of_finite fun r ↦ isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_iUnion fun β ↦ isOpen_setOf_matched hj g β)
  have h : {q : JetData k n | IsMeetJet hj g q} = Subtype.val ''
      (((fun q : matchedData hj g ↦ (q, (1 : ℝ), (6 : ℝ))) ⁻¹'
        {z : matchedData hj g × ℝ × ℝ | ∀ v, v ≠ 0 →
          negProjection (jetRows hj 1 z.1.1.1) (formMatrixOf z.1.1.2.2) *ᵥ v = v →
          ∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j →
            z.2.1 * (v ⬝ᵥ formMatrixOf z.1.1.2.2 *ᵥ v) +
              z.2.2 * (z.1.1.2.1 i * z.1.1.1 v i) ^ 2 < 0}) ∩
        (fun q : matchedData hj g ↦ (q, q.1.2.1)) ⁻¹'
          {z : matchedData hj g × (Fin (k + n) → ℝ) |
            ∀ (v : Fin (n + 1) → ℝ) (Y : ℝ), (v, Y) ≠ 0 → 0 ≤ Y →
            (∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j → |z.1.1.2.1 i * z.1.1.1 v i| ≤ 3 * Y) →
              v ⬝ᵥ formMatrixOf z.1.1.2.2 *ᵥ v ≤ 6 * Y ^ 2 →
                ∀ i : Fin (k + n), ¬ k + n ≤ (i : ℕ) + j → |z.2 i * z.1.1.1 v i| < Y}) := by
    refine Set.ext fun q ↦ ⟨fun hq ↦ ?_, ?_⟩
    · let q' : matchedData hj g := ⟨q, hq.pos, hq.exists_matched⟩
      refine ⟨q', ⟨fun v hv he i hi ↦ ?_, hq.other⟩, rfl⟩
      simpa using hq.fold v hv
        ((orth_rows_iff_negProjection (isMatchedForm_jetRows_one hone q') v).2 he) i hi
    · rintro ⟨q', ⟨hf, ho⟩, rfl⟩
      refine ⟨q'.2.1, q'.2.2, fun v hv hn i hi ↦ ?_, ho⟩
      simpa using hf v hv
        ((orth_rows_iff_negProjection (isMatchedForm_jetRows_one hone q') v).1 hn) i hi
  rw [h]
  exact hQ.isOpenMap_subtype_val _
    (((isOpen_setOf_jetFold hone).preimage (by fun_prop)).inter
      (isOpen_setOf_jetOther.preimage (by fun_prop)))

include hone in
/-- **Every matched triple has a stretch with factor of the form above one.** -/
theorem exists_isJetStretch (q : matchedData hj g) :
    ∃ lc, IsJetStretch j q.1 lc ∧ 1 < lc.2 := by
  have hm := isMatchedForm_jetRows_one hone q
  obtain ⟨τ, hτ, hτh⟩ : ∃ τ : ℝ, 0 < τ ∧ ∀ v, v ≠ 0 →
      negProjection (jetRows hj 1 q.1.1) (formMatrixOf q.1.2.2) *ᵥ v = v →
      ∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j →
        1 * (v ⬝ᵥ formMatrixOf q.1.2.2 *ᵥ v) + τ * (q.1.2.1 i * q.1.1 v i) ^ 2 < 0 := by
    have h : ((fun τ : ℝ ↦ (q, (1 : ℝ), τ)) ⁻¹' _) ∈ 𝓝 (0 : ℝ) :=
      ((isOpen_setOf_jetFold hone).preimage (by fun_prop)).mem_nhds fun v hv he i _ ↦ by
        rw [one_mul, zero_mul, add_zero]
        exact hm.neg_of_orth hv fun z hz ↦ by
          rw [hm.dotProduct_comm_mulVec]
          exact (orth_rows_iff_negProjection hm v).2 he z
            ((jetRows_one_mulVec_eq_zero_iff hj _ z).1 hz)
    exact (Filter.nonempty_of_mem (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h)
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).imp fun τ hτ ↦ ⟨hτ.2, hτ.1⟩
  obtain ⟨ε, hε, hεh⟩ : ∃ ε : ℝ, 0 < ε ∧
      (q, fun _ : Fin (k + n) ↦ ε) ∈ {z : matchedData hj g × (Fin (k + n) → ℝ) |
      ∀ (v : Fin (n + 1) → ℝ) (Y : ℝ), (v, Y) ≠ 0 → 0 ≤ Y →
      (∀ i : Fin (k + n), k + n ≤ (i : ℕ) + j → |z.1.1.2.1 i * z.1.1.1 v i| ≤ 3 * Y) →
        v ⬝ᵥ formMatrixOf z.1.1.2.2 *ᵥ v ≤ 6 * Y ^ 2 →
          ∀ i : Fin (k + n), ¬ k + n ≤ (i : ℕ) + j → |z.2 i * z.1.1.1 v i| < Y} := by
    have h0 : (fun ε : ℝ ↦ (q, fun _ : Fin (k + n) ↦ ε)) ⁻¹' _ ∈ 𝓝 (0 : ℝ) :=
      (isOpen_setOf_jetOther.preimage (by fun_prop)).mem_nhds
        fun v Y hne hY hrows hle i _ ↦ by
        rw [zero_mul, abs_zero]
        refine hY.lt_of_ne fun e ↦ hne ?_
        subst e
        refine Prod.ext ?_ rfl
        by_contra hv
        refine (hm.pos_of_mulVec_eq_zero ((jetRows_one_mulVec_eq_zero_iff hj _ v).2
          fun r hr ↦ ?_) hv).not_ge (hle.trans_eq (by ring))
        exact (mul_eq_zero.1 (abs_nonpos_iff.1 ((hrows r hr).trans_eq (mul_zero _)))).resolve_left
          (q.2.1 r).ne'
    exact (Filter.nonempty_of_mem (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h0)
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).imp fun ε hε ↦ ⟨hε.2, hε.1⟩
  refine ⟨(fun _ ↦ ε, 6 / τ + 1), ⟨fun i _ ↦ hε, le_add_of_nonneg_left (by positivity),
    fun v hv hn i hi ↦ ?_, hεh⟩, lt_add_of_pos_left _ (by positivity)⟩
  have he := (orth_rows_iff_negProjection hm v).1 hn
  have h := hτh v hv he i hi
  have hH : v ⬝ᵥ formMatrixOf q.1.2.2 *ᵥ v < 0 :=
    hm.neg_of_orth hv fun z hz ↦ by
      rw [hm.dotProduct_comm_mulVec]
      exact hn z ((jetRows_one_mulVec_eq_zero_iff hj _ z).1 hz)
  have h6 : 6 / τ * (1 * (v ⬝ᵥ formMatrixOf q.1.2.2 *ᵥ v) +
      τ * (q.1.2.1 i * q.1.1 v i) ^ 2) < 0 := mul_neg_of_pos_of_neg (by positivity) h
  have e : 6 / τ * (τ * (q.1.2.1 i * q.1.1 v i) ^ 2) = 6 * (q.1.2.1 i * q.1.1 v i) ^ 2 := by
    field_simp
  rw [mul_add, e, one_mul] at h6
  linarith

include hone in
/-- **Stretches are chosen continuously** over the matched triples. -/
theorem exists_continuous_jetStretch :
    ∃ σ : C(matchedData hj g, (Fin (k + n) → ℝ) × ℝ),
      ∀ q, IsJetStretch j q.1 (σ q) ∧ 1 < (σ q).2 :=
  exists_continuous_forall_mem_convex_of_local_const
    (t := fun q : matchedData hj g ↦ {lc | IsJetStretch j q.1 lc ∧ 1 < lc.2})
    (fun q ↦ (convex_setOf_isJetStretch j q.1).inter
      ((convex_Ioi (1 : ℝ)).linear_preimage (LinearMap.snd ℝ _ ℝ)))
    fun q ↦ (exists_isJetStretch hone q).imp fun lc hlc ↦
      ((isOpen_setOf_isJetStretch hone).preimage (by fun_prop :
        Continuous fun y : matchedData hj g ↦ (y, lc))).mem_nhds hlc

end TangleGeneral.Higher

end
