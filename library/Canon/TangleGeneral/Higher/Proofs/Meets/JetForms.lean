import Canon.TangleGeneral.Higher.Proofs.Meets.Jet
import Canon.TangleGeneral.Higher.Proofs.Meets.MatchedMarkPath
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetForms
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedPath
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# The forms over a frame of a meet contract

A matched form, with rows chosen continuously, is a form of the meet over the product and the
vectors built from form and rows, so it runs straight to their model.  Products and vectors run
straight to the unit product and vectors chosen continuously in the frame.  So data of a frame,
positive factors and a matched form deform, over the frame, to the unit factors with the model of
the frame alone.

## Main definitions

* `TangleGeneral.Higher.matchedData hj g`: positive factors and matched forms.
* `TangleGeneral.Higher.pairedFrames hj g`: frames with vectors on which all slopes pair
  positively.

## Main results

* `TangleGeneral.Higher.IsMatchedForm.isMeetForm`: matched forms are forms of a meet.
* `TangleGeneral.Higher.exists_contraction_matchedData`: **the data contract over their frames.**
-/

open Matrix Set Function
open scoped unitInterval Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Forms

variable {d j : ℕ} {ι : Type*} {R : ι → Matrix (Fin j) (Fin d) ℝ}
  {β : Matrix (Fin j) (Fin d) ℝ} {H : Matrix (Fin d) (Fin d) ℝ}

/-- The vectors of the negative directions on which the rows are the unit ones. -/
def negDuals (β : Matrix (Fin j) (Fin d) ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin j) ℝ :=
  H⁻¹ * βᵀ * (β * H⁻¹ * βᵀ)⁻¹

/-- **A form matched with one set of rows for all slopes is a form of the meet** over the product
with the sign changed and the vectors dual to the rows. -/
theorem IsMatchedForm.isMeetForm [Nonempty ι] (h : ∀ i, IsMatchedForm (R i) β H) :
    IsMeetForm R (reflectForm β H) (negDuals β H) H ∧
      ∀ i c, c ≠ 0 → 0 < (R i * negDuals β H) *ᵥ c ⬝ᵥ c := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h₀ := h i₀
  have hβV : β * negDuals β H = 1 := by
    rw [negDuals, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ h₀.isUnit_det_inv]
  have hHV : H * negDuals β H = βᵀ * (β * H⁻¹ * βᵀ)⁻¹ := by
    rw [negDuals, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ h₀.isUnit_det,
      Matrix.one_mul]
  set M := (β * H⁻¹ * βᵀ)⁻¹ with hM
  have hMT : Mᵀ = M := by
    rw [hM, transpose_nonsing_inv]
    simp [transpose_mul, transpose_nonsing_inv, h₀.symm, Matrix.mul_assoc]
  have hGV : reflectForm β H * negDuals β H = -(βᵀ * M) := by
    rw [reflectForm, Matrix.sub_mul, hHV, Matrix.smul_mul, Matrix.mul_assoc _ β, hβV,
      Matrix.mul_one, two_smul]
    abel
  have hprod : productRows (reflectForm β H) (negDuals β H) = β := by
    have hVG : (negDuals β H)ᵀ * reflectForm β H = -(M * β) := by
      have hGT : (reflectForm β H)ᵀ = reflectForm β H :=
        (conjTranspose_eq_transpose_of_trivial _).symm.trans h₀.posDef_reflectForm.isHermitian
      have := congrArg Matrix.transpose hGV
      rwa [transpose_mul, hGT, transpose_neg, transpose_mul, transpose_transpose, hMT] at this
    have hu : IsUnit M.det := by
      rw [hM]
      exact isUnit_nonsing_inv_det _ h₀.isUnit_det_inv
    rw [productRows, Matrix.mul_assoc (((negDuals β H)ᵀ * _ * _)⁻¹), hVG,
      Matrix.neg_mul, Matrix.mul_assoc M, hβV, Matrix.mul_one]
    have e : (-M)⁻¹ = -M⁻¹ := inv_eq_right_inv (by
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, mul_nonsing_inv _ hu])
    rw [e, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, nonsing_inv_mul _ hu,
      Matrix.one_mul]
  have horth : ∀ c z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ (negDuals β H *ᵥ c) = 0 := fun c z hz ↦ by
    rw [negDuals, ← mulVec_mulVec c (H⁻¹ * βᵀ)]
    exact h₀.orth_inv_mulVec _ z hz
  have hc : ∀ c, β *ᵥ (negDuals β H *ᵥ c) = c := fun c ↦ by
    rw [mulVec_mulVec, hβV, one_mulVec]
  have hV : ∀ c, c ≠ 0 → negDuals β H *ᵥ c ≠ 0 := fun c hne e ↦
    hne (by rw [← hc c, e, mulVec_zero])
  refine ⟨⟨h₀.symm, fun c z hz ↦ horth c z (hprod ▸ hz),
    fun c hne ↦ h₀.neg_of_orth (hV c hne) (horth c), fun i ↦ hprod.symm ▸ (h i).slope⟩,
    fun i c hne ↦ ?_⟩
  have := (h i).slope _ (hV c hne) (h₀.neg_of_orth (hV c hne) (horth c)).le
  rwa [hc, mulVec_mulVec] at this

/-- The vectors dual to the rows move continuously. -/
theorem continuous_negDuals {X : Type*} [TopologicalSpace X]
    {R β : X → Matrix (Fin j) (Fin d) ℝ} {H : X → Matrix (Fin d) (Fin d) ℝ}
    (hβ : Continuous β) (hH : Continuous H) (h : ∀ x, IsMatchedForm (R x) (β x) (H x)) :
    Continuous (fun x ↦ negDuals (β x) (H x)) ∧
      Continuous (fun x ↦ reflectForm (β x) (H x)) := by
  have hHi := continuous_matrix_inv hH fun x ↦ (h x).isUnit_det
  have hM := continuous_matrix_inv ((hβ.matrix_mul hHi).matrix_mul hβ.matrix_transpose)
    fun x ↦ (h x).isUnit_det_inv
  exact ⟨(hHi.matrix_mul hβ.matrix_transpose).matrix_mul hM,
    hH.sub (((hβ.matrix_transpose.matrix_mul hM).matrix_mul hβ).const_smul (2 : ℝ))⟩

end Forms

variable {k n j : ℕ} {ι : Type*}

/-- **Positive factors and forms matched with the rows of the frame after every matrix.** -/
def matchedData (hj : j ≤ n) (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    Set (JetData k n) :=
  {q | (∀ r, 0 < q.2.1 r) ∧
    ∃ β, ∀ i, IsMatchedForm (jetRows hj (g i) q.1) β (formMatrixOf q.2.2)}

/-- **The frames with vectors on which the slopes of all matrices pair positively.** -/
def pairedFrames (hj : j ≤ n) (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :
    Set ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :=
  {D | ∃ V : Matrix (Fin (n + 1)) (Fin j) ℝ,
    ∀ i c, c ≠ 0 → 0 < (jetRows hj (g i) D * V) *ᵥ c ⬝ᵥ c}

variable (hj : j ≤ n) (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)

/-- The matrix of a form is linear. -/
theorem formMatrixOf_add (B B' : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    formMatrixOf (B + B') = formMatrixOf B + formMatrixOf B' :=
  Matrix.ext fun a b ↦ by simp [formMatrixOf]; ring

/-- The form of a symmetric matrix has this matrix. -/
theorem formMatrixOf_matrixForm {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : Mᵀ = M) :
    formMatrixOf (matrixForm M) = M :=
  Matrix.ext fun a b ↦ by
    have e : M b a = M a b := congrFun (congrFun hM a) b
    simp [formMatrixOf, matrixForm_apply, e]
    ring

/-- Forms and rows after a matrix move continuously. -/
theorem continuous_formMatrixOf_jetRows :
    Continuous (formMatrixOf (n := n)) ∧
      ∀ G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ, Continuous (jetRows hj G) := by
  refine ⟨continuous_pi fun a ↦ continuous_pi fun b ↦ ?_, fun G ↦
    continuous_pi fun a ↦ continuous_pi fun b ↦ ?_⟩
  · simp only [formMatrixOf, Matrix.of_apply]
    fun_prop
  · simp only [jetRows, lastRows, Matrix.submatrix_apply, Matrix.mul_apply,
      LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    fun_prop

/-- The frames on which given vectors pair positively form an open set. -/
theorem isOpen_setOf_pairing [Finite ι] (V : Matrix (Fin (n + 1)) (Fin j) ℝ) :
    IsOpen {D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) |
      ∀ i c, c ≠ 0 → 0 < (jetRows hj (g i) D * V) *ᵥ c ⬝ᵥ c} := by
  simp only [ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have hC : IsClosed {z : ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) × (Fin j → ℝ) |
      (jetRows hj (g i) z.1 * V) *ᵥ z.2 ⬝ᵥ z.2 ≤ 0} :=
    isClosed_le ((((((continuous_formMatrixOf_jetRows hj).2 (g i)).comp
      continuous_fst).matrix_mul continuous_const).matrix_mulVec continuous_snd).dotProduct
        continuous_snd) continuous_const
  convert CobordismGeneral.Generation.isOpen_setOf_forall_notMem
    (isCompact_sphere (0 : Fin j → ℝ) 1) hC using 1
  refine Set.ext fun D ↦ ?_
  simp only [mem_iInter, mem_ofPred_eq, not_le]
  refine ⟨fun h c hc ↦ h c (ne_zero_of_mem_unit_sphere ⟨c, hc⟩), fun h c hc ↦ ?_⟩
  have hn : 0 < ‖c‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hc)
  have := h (‖c‖⁻¹ • c) (by simp [norm_smul, (norm_pos_iff.2 hc).ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at this
  exact pos_of_mul_pos_right this (mul_self_nonneg _)

/-- Data with given rows matched form an open set among those with symmetric forms. -/
theorem isOpen_setOf_matched [Finite ι] (β : Matrix (Fin j) (Fin (n + 1)) ℝ) :
    IsOpen {q : JetData k n |
      ∀ i, IsMatchedForm (jetRows hj (g i) q.1) β (formMatrixOf q.2.2)} := by
  obtain ⟨hF, hR⟩ := continuous_formMatrixOf_jetRows (k := k) (n := n) hj
  have hq : ∀ {m : ℕ} {v : JetData k n × (Fin m → ℝ) → Fin (n + 1) → ℝ}, Continuous v →
      Continuous fun z : JetData k n × (Fin m → ℝ) ↦
        v z ⬝ᵥ formMatrixOf z.1.2.2 *ᵥ v z := fun hv ↦
    hv.dotProduct ((hF.comp continuous_fst.snd.snd).matrix_mulVec hv)
  rw [ofPred_forall]
  refine isOpen_iInter_of_finite fun i ↦ ?_
  have e : {q : JetData k n | IsMatchedForm (jetRows hj (g i) q.1) β (formMatrixOf q.2.2)} =
      {q | IsSlopeForm (jetRows hj (g i) q.1) β (formMatrixOf q.2.2)} ∩
        ⋃ V : Matrix (Fin (n + 1)) (Fin j) ℝ,
          {q | ∀ c, c ≠ 0 → (V *ᵥ c) ⬝ᵥ formMatrixOf q.2.2 *ᵥ (V *ᵥ c) < 0} :=
    Set.ext fun q ↦ ⟨fun h ↦ ⟨h.slope, mem_iUnion.2 h.exists_neg⟩,
      fun h ↦ ⟨transpose_formMatrixOf _, h.1, mem_iUnion.1 h.2⟩⟩
  rw [e]
  refine IsOpen.inter ?_ (isOpen_iUnion fun V ↦ ?_)
  · have hC : IsClosed {z : JetData k n × (Fin (n + 1) → ℝ) |
        z.2 ⬝ᵥ formMatrixOf z.1.2.2 *ᵥ z.2 ≤ 0 ∧
          jetRows hj (g i) z.1.1 *ᵥ z.2 ⬝ᵥ β *ᵥ z.2 ≤ 0} :=
      (isClosed_le (hq continuous_snd) continuous_const).inter (isClosed_le
        ((((hR (g i)).comp continuous_fst.fst).matrix_mulVec continuous_snd).dotProduct
          (continuous_const.matrix_mulVec continuous_snd)) continuous_const)
    convert CobordismGeneral.Generation.isOpen_setOf_forall_notMem
      (isCompact_sphere (0 : Fin (n + 1) → ℝ) 1) hC using 1
    refine Set.ext fun q ↦ ⟨fun h u hu ⟨hle, hpair⟩ ↦
      (h u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩) hle).not_ge hpair, fun h u hu hle ↦ ?_⟩
    by_contra hpair
    have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    refine h (‖u‖⁻¹ • u) (by simp [norm_smul, hn.ne']) ⟨?_, ?_⟩
    · simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hle
    · simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) (not_lt.1 hpair)
  · have hC : IsClosed {z : JetData k n × (Fin j → ℝ) |
        0 ≤ (V *ᵥ z.2) ⬝ᵥ formMatrixOf z.1.2.2 *ᵥ (V *ᵥ z.2)} :=
      isClosed_le continuous_const (hq (continuous_const.matrix_mulVec continuous_snd))
    convert CobordismGeneral.Generation.isOpen_setOf_forall_notMem
      (isCompact_sphere (0 : Fin j → ℝ) 1) hC using 1
    refine Set.ext fun q ↦ ⟨fun h c hc ↦
      (h c (ne_zero_of_mem_unit_sphere ⟨c, hc⟩)).not_ge, fun h c hc ↦ ?_⟩
    by_contra hle
    refine h (‖c‖⁻¹ • c) (by simp [norm_smul, hc]) ?_
    simp only [mem_ofPred_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (not_lt.1 hle)

/-- **Rows matched with the forms are chosen continuously.** -/
theorem exists_continuous_rows [Finite ι] :
    ∃ β : C(matchedData hj g, Matrix (Fin j) (Fin (n + 1)) ℝ), ∀ (q : matchedData hj g) (i : ι),
      IsMatchedForm (jetRows hj (g i) q.1.1) (β q) (formMatrixOf q.1.2.2) := by
  refine exists_continuous_forall_mem_convex_of_local_const
    (t := fun q : matchedData hj g ↦
      {β | ∀ i, IsMatchedForm (jetRows hj (g i) q.1.1) β (formMatrixOf q.1.2.2)})
    (fun q β hβ β' hβ' a b ha hb hab i ↦ ?_) fun q ↦ ?_
  · have := (hβ i).lineTo (hβ' i) (t := b) ⟨hb, by linarith⟩
    rwa [show 1 - b = a by linarith] at this
  · obtain ⟨β, hβ⟩ := q.2.2
    exact ⟨β, ((isOpen_setOf_matched hj g β).preimage continuous_subtype_val).mem_nhds hβ⟩

variable {hj g}

/-- The matrices of forms of a meet give matched data. -/
theorem mem_matchedData_of_isMeetForm {D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {a : Fin (k + n) → ℝ} (ha : ∀ r, 0 < a r)
    {B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {V : Matrix (Fin (n + 1)) (Fin j) ℝ}
    (h : IsMeetForm (fun i ↦ jetRows hj (g i) D) G V (formMatrixOf B)) :
    ((D, a, B) : JetData k n) ∈ matchedData hj g :=
  ⟨ha, _, h.isMatchedForm⟩

variable (hj g)

/-- **The model over a frame** with a product and paired vectors is a form of the meet there. -/
theorem isMeetForm_frameModel [Fintype ι] [Nonempty ι]
    (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (V : Matrix (Fin (n + 1)) (Fin j) ℝ)
    (hG : G.PosDef) (hp : ∀ i c, c ≠ 0 → 0 < (jetRows hj (g i) D * V) *ᵥ c ⬝ᵥ c) :
    IsMeetForm (fun i ↦ jetRows hj (g i) D) G V
      (formMatrixOf (matrixForm (meetFormModel (fun i ↦ jetRows hj (g i) D) G V))) := by
  have h := isMeetForm_meetFormModel (R := fun i ↦ jetRows hj (g i) D) hG hp
    fun c hc ↦ mulVec_ne_zero_of_pairing (hp (Classical.arbitrary ι)) hc
  rwa [formMatrixOf_matrixForm h.symm]

/-- **The models move continuously** with frame, product and vectors. -/
theorem continuous_frameModel [Fintype ι] [Nonempty ι] {Z : Type} [TopologicalSpace Z]
    {D : Z → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {G : Z → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {V : Z → Matrix (Fin (n + 1)) (Fin j) ℝ}
    (hD : Continuous D) (hG : Continuous G) (hV : Continuous V) (hpd : ∀ z, (G z).PosDef)
    (hp : ∀ z i c, c ≠ 0 → 0 < (jetRows hj (g i) (D z) * V z) *ᵥ c ⬝ᵥ c) :
    Continuous fun z ↦
      matrixForm (meetFormModel (fun i ↦ jetRows hj (g i) (D z)) (G z) (V z)) := by
  have h := continuous_meetFormModel (R := fun z i ↦ jetRows hj (g i) (D z))
    (continuous_pi fun i ↦ ((continuous_formMatrixOf_jetRows hj).2 (g i)).comp hD) hG hV hpd hp
    fun z c hc ↦ mulVec_ne_zero_of_pairing (hp z (Classical.arbitrary ι)) hc
  exact continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
    (((continuous_apply b).comp ((continuous_apply a).comp h)).smul continuous_const)

/-- **Matched data contract over their frames** to unit factors with a form chosen continuously in
the frame. -/
theorem exists_contraction_matchedData [Fintype ι] [Nonempty ι] :
    ∃ (τ₀ : C(pairedFrames hj g, matchedData hj g))
      (Φ : C(I × matchedData hj g, matchedData hj g)),
      (∀ D, (τ₀ D).1.1 = D.1) ∧ (∀ p, (Φ p).1.1 = p.2.1.1) ∧ (∀ q, Φ (0, q) = q) ∧
        ∀ q : matchedData hj g, ∃ D : pairedFrames hj g, D.1 = q.1.1 ∧ Φ (1, q) = τ₀ D := by
  obtain ⟨hF, hR⟩ := continuous_formMatrixOf_jetRows (k := k) (n := n) hj
  obtain ⟨β, hβ⟩ := exists_continuous_rows hj g
  obtain ⟨V₀, hV₀⟩ : ∃ V : C(pairedFrames hj g, Matrix (Fin (n + 1)) (Fin j) ℝ),
      ∀ (D : pairedFrames hj g) (i : ι) (c : Fin j → ℝ), c ≠ 0 →
        0 < (jetRows hj (g i) D.1 * V D) *ᵥ c ⬝ᵥ c := by
    refine exists_continuous_forall_mem_convex_of_local_const
      (t := fun D : pairedFrames hj g ↦
        {V | ∀ i c, c ≠ 0 → 0 < (jetRows hj (g i) D.1 * V) *ᵥ c ⬝ᵥ c})
      (fun D V hV V' hV' a b ha hb hab i c hc ↦ ?_) fun D ↦ ?_
    · simp only [Matrix.mul_add, Matrix.mul_smul, add_mulVec, smul_mulVec, add_dotProduct,
        smul_dotProduct, smul_eq_mul]
      exact (convex_Ioi (0 : ℝ)) (hV i c hc) (hV' i c hc) ha hb hab
    · obtain ⟨V, hV⟩ := D.2
      exact ⟨V, ((isOpen_setOf_pairing hj g V).preimage continuous_subtype_val).mem_nhds hV⟩
  -- the product, the vectors and the frame of matched data
  let G : matchedData hj g → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun q ↦ reflectForm (β q) (formMatrixOf q.1.2.2)
  let V : matchedData hj g → Matrix (Fin (n + 1)) (Fin j) ℝ :=
    fun q ↦ negDuals (β q) (formMatrixOf q.1.2.2)
  have hmeet : ∀ q : matchedData hj g, IsMeetForm (fun i ↦ jetRows hj (g i) q.1.1) (G q) (V q)
      (formMatrixOf q.1.2.2) ∧ ∀ i c, c ≠ 0 → 0 < (jetRows hj (g i) q.1.1 * V q) *ᵥ c ⬝ᵥ c :=
    fun q ↦ IsMatchedForm.isMeetForm (R := fun i ↦ jetRows hj (g i) q.1.1) (hβ q)
  obtain ⟨hVc, hGc⟩ : Continuous V ∧ Continuous G :=
    continuous_negDuals (R := fun q : matchedData hj g ↦
      jetRows hj (g (Classical.arbitrary ι)) q.1.1)
      β.continuous (hF.comp continuous_subtype_val.snd.snd) fun q ↦ hβ q _
  let fr : C(matchedData hj g, pairedFrames hj g) :=
    ⟨fun q ↦ ⟨q.1.1, V q, (hmeet q).2⟩, continuous_subtype_val.fst.subtype_mk _⟩
  have hmodel := isMeetForm_frameModel hj g
  have hmc := @continuous_frameModel _ _ _ _ hj g _ _
  let τ₀ : C(pairedFrames hj g, matchedData hj g) :=
    ⟨fun D ↦ ⟨(D.1, 1, matrixForm (meetFormModel (fun i ↦ jetRows hj (g i) D.1) 1 (V₀ D))),
      mem_matchedData_of_isMeetForm (fun _ ↦ one_pos) (hmodel D.1 1 (V₀ D) PosDef.one (hV₀ D))⟩,
      (continuous_subtype_val.prodMk (continuous_const.prodMk (hmc continuous_subtype_val
        continuous_const V₀.continuous (fun _ ↦ PosDef.one) hV₀))).subtype_mk _⟩
  let N : C(matchedData hj g, matchedData hj g) :=
    ⟨fun q ↦ ⟨(q.1.1, 1, matrixForm (formMatrixOf q.1.2.2)), fun _ ↦ one_pos, β q, fun i ↦ by
      rw [formMatrixOf_matrixForm (transpose_formMatrixOf _)]
      exact hβ q i⟩,
      (continuous_subtype_val.fst.prodMk (continuous_const.prodMk
        (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
          (((continuous_apply b).comp ((continuous_apply a).comp
            (hF.comp continuous_subtype_val.snd.snd))).smul continuous_const)))).subtype_mk _⟩
  let A : C(matchedData hj g, matchedData hj g) :=
    ⟨fun q ↦ ⟨(q.1.1, 1, matrixForm (meetFormModel (fun i ↦ jetRows hj (g i) q.1.1) (G q) (V q))),
      mem_matchedData_of_isMeetForm (fun _ ↦ one_pos)
        (hmodel _ _ _ (hβ q (Classical.arbitrary ι)).posDef_reflectForm (hmeet q).2)⟩,
      (continuous_subtype_val.fst.prodMk (continuous_const.prodMk (hmc continuous_subtype_val.fst
        hGc hVc (fun q ↦ (hβ q (Classical.arbitrary ι)).posDef_reflectForm)
          fun q ↦ (hmeet q).2))).subtype_mk _⟩
  -- the three stretches, each over the frames
  let P : C(matchedData hj g, matchedData hj g) → Prop := fun f ↦ ∀ q, (f q).1.1 = q.1.1
  have hsym : ∀ (B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (t : ℝ),
      formMatrixOf ((1 - t) • B + t • matrixForm (formMatrixOf B)) = formMatrixOf B := fun B t ↦ by
    rw [formMatrixOf_add, formMatrixOf_smul, formMatrixOf_smul,
      formMatrixOf_matrixForm (transpose_formMatrixOf B), ← add_smul, sub_add_cancel, one_smul]
  have h₁ : ContinuousMap.HomotopicWith (ContinuousMap.id (matchedData hj g)) N P := by
    refine ⟨⟨⟨⟨fun p ↦ ⟨(p.2.1.1, (1 - (p.1 : ℝ)) • p.2.1.2.1 + (p.1 : ℝ) • 1,
      (1 - (p.1 : ℝ)) • p.2.1.2.2 + (p.1 : ℝ) • (N p.2).1.2.2), fun r ↦ ?_, β p.2, fun i ↦ ?_⟩,
      ?_⟩, fun q ↦ ?_, fun q ↦ ?_⟩, fun _ _ ↦ rfl⟩⟩
    · exact (convex_Ioi (0 : ℝ)) (p.2.2.1 r)
        (show (0 : ℝ) < (1 : Fin (k + n) → ℝ) r from one_pos) (sub_nonneg.2 p.1.2.2) p.1.2.1
        (sub_add_cancel 1 _)
    · show IsMatchedForm _ _ (formMatrixOf ((1 - (p.1 : ℝ)) • p.2.1.2.2 +
        (p.1 : ℝ) • matrixForm (formMatrixOf p.2.1.2.2)))
      rw [hsym]
      exact hβ p.2 i
    · have ht : Continuous fun p : I × matchedData hj g ↦ (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hv : Continuous fun p : I × matchedData hj g ↦ p.2.1 :=
        continuous_subtype_val.comp continuous_snd
      exact (hv.fst.prodMk ((((continuous_const.sub ht).smul hv.snd.fst).add
        (ht.smul continuous_const)).prodMk (((continuous_const.sub ht).smul hv.snd.snd).add
          (ht.smul (continuous_subtype_val.comp (N.continuous.comp continuous_snd)).snd.snd))
            )).subtype_mk _
    · exact Subtype.ext (by simp)
    · exact Subtype.ext (by simp [N]; rfl)
  have h₂ : ContinuousMap.HomotopicWith N A P := by
    refine ⟨⟨⟨⟨fun p ↦ ⟨(p.2.1.1, 1,
      (1 - (p.1 : ℝ)) • (N p.2).1.2.2 + (p.1 : ℝ) • (A p.2).1.2.2),
        mem_matchedData_of_isMeetForm (G := G p.2) (V := V p.2) (fun _ ↦ one_pos) ?_⟩,
      ?_⟩, fun q ↦ ?_, fun q ↦ ?_⟩, fun _ _ ↦ rfl⟩⟩
    · have hA := hmodel p.2.1.1 (G p.2) (V p.2)
        (hβ p.2 (Classical.arbitrary ι)).posDef_reflectForm (hmeet p.2).2
      have hN := (hmeet p.2).1
      rw [← formMatrixOf_matrixForm (transpose_formMatrixOf p.2.1.2.2)] at hN
      rw [formMatrixOf_add, formMatrixOf_smul, formMatrixOf_smul]
      exact convex_setOf_isMeetForm _ _ _ hN hA (sub_nonneg.2 p.1.2.2) p.1.2.1
        (sub_add_cancel 1 _)
    · have ht : Continuous fun p : I × matchedData hj g ↦ (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      have hv : ∀ f : C(matchedData hj g, matchedData hj g),
          Continuous fun p : I × matchedData hj g ↦ (f p.2).1 := fun f ↦
        continuous_subtype_val.comp (f.continuous.comp continuous_snd)
      exact ((continuous_subtype_val.comp continuous_snd).fst.prodMk (continuous_const.prodMk
        (((continuous_const.sub ht).smul (hv N).snd.snd).add
          (ht.smul (hv A).snd.snd)))).subtype_mk _
    · exact Subtype.ext (by simp [N]; rfl)
    · exact Subtype.ext (by simp [A])
  have h₃ : ContinuousMap.HomotopicWith A (τ₀.comp fr) P := by
    let G' : I × matchedData hj g → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      fun p ↦ (1 - (p.1 : ℝ)) • G p.2 + (p.1 : ℝ) • 1
    let V' : I × matchedData hj g → Matrix (Fin (n + 1)) (Fin j) ℝ :=
      fun p ↦ (1 - (p.1 : ℝ)) • V p.2 + (p.1 : ℝ) • V₀ (fr p.2)
    have hG' : ∀ p, (G' p).PosDef := fun p ↦
      posDef_line (hβ p.2 (Classical.arbitrary ι)).posDef_reflectForm PosDef.one p.1.2
    have hV' : ∀ p i c, c ≠ 0 → 0 < (jetRows hj (g i) p.2.1.1 * V' p) *ᵥ c ⬝ᵥ c :=
      fun p i c hc ↦ by
        simp only [V', Matrix.mul_add, Matrix.mul_smul, add_mulVec, smul_mulVec, add_dotProduct,
          smul_dotProduct, smul_eq_mul]
        exact (convex_Ioi (0 : ℝ)) ((hmeet p.2).2 i c hc) (hV₀ (fr p.2) i c hc)
          (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)
    have ht : Continuous fun p : I × matchedData hj g ↦ (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine ⟨⟨⟨⟨fun p ↦ ⟨(p.2.1.1, 1, matrixForm (meetFormModel
        (fun i ↦ jetRows hj (g i) p.2.1.1) (G' p) (V' p))),
        mem_matchedData_of_isMeetForm (fun _ ↦ one_pos) (hmodel _ _ _ (hG' p) (hV' p))⟩,
      ?_⟩, fun q ↦ ?_, fun q ↦ ?_⟩, fun _ _ ↦ rfl⟩⟩
    · exact ((continuous_subtype_val.comp continuous_snd).fst.prodMk (continuous_const.prodMk
        (hmc (continuous_subtype_val.comp continuous_snd).fst
          (((continuous_const.sub ht).smul (hGc.comp continuous_snd)).add
            (ht.smul continuous_const))
          (((continuous_const.sub ht).smul (hVc.comp continuous_snd)).add
            (ht.smul (V₀.continuous.comp (fr.continuous.comp continuous_snd))))
          hG' hV'))).subtype_mk _
    · exact Subtype.ext (by simp [G', V', A])
    · exact Subtype.ext (by simp [G', V', τ₀, fr])
  obtain ⟨Φ⟩ := (h₁.trans h₂).trans h₃
  exact ⟨τ₀, Φ.toHomotopy.toContinuousMap, fun _ ↦ rfl, fun p ↦ Φ.prop p.1 p.2,
    fun q ↦ Φ.apply_zero q, fun q ↦ ⟨fr q, rfl, Φ.apply_one q⟩⟩

end TangleGeneral.Higher

end
