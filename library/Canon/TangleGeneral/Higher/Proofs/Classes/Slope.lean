import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Exists
import Canon.CobordismGeneral.Generation.Proofs.Slopes.HessianScale
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Open
import Canon.TangleGeneral.Higher.Proofs.Classes.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The slope classes of changes of the horizontal coordinates

At the step of index `j` the slope class of a matrix `g` of the horizontal coordinates allows the
earlier data, and those new data which meet the slope conditions of bordisms when the slope of a
vector is read as the last coordinates, after `g`, of the horizontal coordinates recorded with the
label.  At a birth the pairing is that of the Morse points near it, whose framing rows are not
cleared, and the last row rises along the kernel as the cubic term does; thus the classes are open
and do not see positive factors of the height.  Where the recorded vectors are independent, those
of countably many matrices of positive determinant exhaust the step.

## Main definitions

* `CobordismGeneral.CriticalData.IsFoldSlope j`: the slope condition at the births.
* `TangleGeneral.Higher.slopeData g J`: the data with the slopes after the matrix.
* `TangleGeneral.Higher.IsSlopeStep g j`: the data of the slope class.

## Main results

* `TangleGeneral.Higher.isOpenCondition_isSlopeStep`: openness.
* `TangleGeneral.Higher.IsSlopeStep.of_smul`: positive factors of the height.
* `TangleGeneral.Higher.exists_countable_isSlopeStep`: countably many classes exhaust the step.
-/

open Set Filter Matrix Module CobordismGeneral
open CobordismGeneral.Generation (rowDir rowSlope)
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.CriticalData

variable {n j : ℕ} (J : CriticalData (n + 1))

/-- The slope condition at the births of indices `j` and `j + 1` and the Morse points of index
`j + 1`, which below the top index is that of these Morse points: the pairing of these with the
negative directions, where the untimed framing row vanishes, and along a kernel vector among them
the last row rises as the cubic term does. -/
def IsFoldSlope (j : ℕ) : Prop :=
  ∀ (h : j ≤ n), 0 < n → ∀ (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
    IsNegativeProjection J.hessianMatrix (j + 1) P →
      (∀ u, u ≠ 0 → J.hessian u u ≤ 0 → J.IsTimed h P u →
        0 < J.morsePairing (Nat.succ_le_succ h) P u) ∧
        ∀ v, P *ᵥ v = v → v ⬝ᵥ v = 1 → (∀ w, J.hessian v w = 0) →
          0 < J.slope v (rowDir (Fin.last j)) * J.cubic v

variable {J}

/-- The condition reads only the lower times. -/
theorem isFoldSlope_congr {S T : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (hST : ∀ u (i : Fin n), S u i.castSucc = T u i.castSucc)
    (hS : IsFoldSlope { J with slope := S } j) : IsFoldSlope { J with slope := T } j := by
  intro h hn P hP
  obtain ⟨hS₁, hS₂⟩ := hS h hn P hP
  have key : ∀ u (i : Fin (j + 1)), S u (rowDir i) = T u (rowDir i) := fun u i ↦ by
    obtain ⟨d, hd⟩ := Fin.exists_castSucc_eq.2 (Generation.rowDir_ne_last_of_pos hn i)
    simp only [← hd, hST]
  exact ⟨fun u hu hneg ht ↦ (hS₁ u hu hneg ht).trans_eq
    (by simp only [morsePairing, key]),
    fun v hv h₁ hker ↦ by simpa only [key] using hS₂ v hv h₁ hker⟩

/-- The condition reads the cubic term only on the kernel. -/
theorem isKernelDetermined_isFoldSlope (j : ℕ) :
    IsKernelDetermined fun J : CriticalData (n + 1) ↦ J.IsFoldSlope j := by
  rintro ⟨H, C, T, L⟩ ⟨H', C', T', L'⟩ - rfl e hc hz h hn P hP
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
  obtain ⟨hz₁, hz₂⟩ := hz h hn P hP
  refine ⟨hz₁, fun v hv h₁ hker ↦ ?_⟩
  have ec : C' v v v = C v v v := hc v (ContinuousLinearMap.ext hker)
  have h₂ := hz₂ v hv h₁ hker
  simp only [ofJet] at h₂ ⊢
  simp only [ec]
  exact h₂

/-- The condition is open in the jets. -/
theorem isOpen_isFoldSlope (j : ℕ) :
    IsOpen {z : CriticalJet (n + 1) | (ofJet z).IsFoldSlope j} := by
  by_cases h : j ≤ n ∧ 0 < n
  swap
  · convert isOpen_univ (X := CriticalJet (n + 1))
    exact eq_univ_of_forall fun z h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h
  let C : Set (CriticalJet (n + 1) ×
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    {p | IsNegativeProjection (ofJet p.1).hessianMatrix (j + 1) p.2.1} ∩
      (({p | (ofJet p.1).hessian p.2.2.2 p.2.2.2 ≤ 0} ∩
          (⋂ (i : Fin (j + 1)) (_ : n + i < j + 1),
            {p | p.2.1 *ᵥ p.1.2.2.2 (i.castLE (Nat.succ_le_succ h.1)) ⬝ᵥ p.2.2.2 = 0}) ∩
          {p | (ofJet p.1).morsePairing (Nat.succ_le_succ h.1) p.2.1 p.2.2.2 ≤ 0}) ∪
        ({p | p.2.1 *ᵥ p.2.2.1 = p.2.2.1} ∩ (⋂ w, {p | (ofJet p.1).hessian p.2.2.1 w = 0}) ∩
          {p | (ofJet p.1).slope p.2.2.1 (rowDir (Fin.last j)) * (ofJet p.1).cubic p.2.2.1 ≤ 0}))
  have hC : IsClosed C := by
    refine ((isClosed_isNegativeProjection (j + 1)).preimage
        ((Generation.continuous_hessianMatrix_ofJet.comp continuous_fst).prodMk
          continuous_snd.fst)).inter
      ((((isClosed_le ?_ continuous_const).inter (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq ?_ continuous_const)).inter (isClosed_le ?_ continuous_const)).union
          (((isClosed_eq (continuous_snd.fst.matrix_mulVec continuous_snd.snd.fst)
              continuous_snd.snd.fst).inter
            (isClosed_iInter fun w ↦ isClosed_eq ?_ continuous_const)).inter
              (isClosed_le ?_ continuous_const)))
    all_goals (try simp only [morsePairing, ofJet]); fun_prop
  convert Generation.isOpen_setOf_forall_notMem (Generation.isCompact_smallMatrices.prod
    (Generation.isCompact_unitVectors.prod Generation.isCompact_unitVectors)) hC using 1
  refine Set.ext fun z ↦ ⟨fun hz q hq ⟨hP, hbad⟩ ↦ ?_,
    fun hz h₀ _ P hP ↦ ⟨fun u hu hneg ht ↦ ?_, fun v hv h₁ hker ↦ ?_⟩⟩
  · obtain ⟨hz₁, hz₂⟩ := hz h.1 h.2 q.1 hP
    rcases hbad with ⟨⟨hneg, ht⟩, hle⟩ | ⟨⟨hv, hker⟩, hle⟩
    · exact (hz₁ q.2.2 (fun e ↦ by simpa [Generation.unitVectors, e] using hq.2.2) hneg
        fun i hi ↦ mem_iInter₂.1 ht i hi).not_ge hle
    · exact (hz₂ q.2.1 hv hq.2.1 fun w ↦ mem_iInter.1 hker w).not_ge hle
  · obtain ⟨c, hc, hcu⟩ := Generation.exists_smul_mem_unitVectors hu
    by_contra hle
    refine hz (P, c • u, c • u) ⟨Generation.mem_smallMatrices hP, hcu, hcu⟩
      ⟨hP, Or.inl ⟨⟨Generation.hessian_ofJet_smul_nonpos z hc u hneg,
        mem_iInter₂.2 fun i hi ↦ ?_⟩, ?_⟩⟩
    · have := ht i hi
      simp only [ofJet] at this
      simp [dotProduct_smul, this]
    · simp only [mem_ofPred_eq, Generation.morsePairing_ofJet_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hle)
  · by_contra hle
    exact hz (P, v, v) ⟨Generation.mem_smallMatrices hP, h₁, h₁⟩
      ⟨hP, Or.inr ⟨⟨hv, mem_iInter.2 hker⟩, not_lt.1 hle⟩⟩

end CobordismGeneral.CriticalData

namespace TangleGeneral.Higher

variable {k n m j : ℕ}

/-- Labels recording a frame in `m` horizontal coordinates. -/
abbrev FramedLabel (m n : ℕ) : Type :=
  (Fin (n + 1) → Fin (n + 1) → ℝ) × (Fin (n + 1) → Fin m → ℝ)

/-- The slopes of recorded vectors: their last `n` coordinates after the matrix. -/
def rowVectors (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (F : Fin (n + 1) → Fin (k + n) → ℝ)
    (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun a : Fin n ↦ (g *ᵥ F i) (Fin.natAdd k a)) 0

/-- The data with the slopes of the recorded vectors after the matrix. -/
def slopeData (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (J : CriticalData (n + 1) (FramedLabel (k + n) n)) : CriticalData (n + 1) where
  hessian := J.hessian
  cubic := J.cubic
  slope u := frameMap (rowVectors g J.label.2) u
  label := J.label.1

/-- The slope conditions of the new data of index `j`, Morse points and births. -/
def HasSlope (j : ℕ) (J : CriticalData (n + 1)) : Prop :=
  J.IsMorseSlope j ∧ ∀ i, i + 1 = j → J.IsFoldSlope i

/-- The slope class of a matrix at the step of index `j`: the data allowed before the step, and
those allowed at its end which have the slope. -/
def IsSlopeStep (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ)
    (J : CriticalData (n + 1) (FramedLabel (k + n) n)) : Prop :=
  (slopeData g J).IsInFiltration j ∨ (slopeData g J).IsAllowed j ∧ HasSlope j (slopeData g J)

variable {g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {J J' : CriticalData (n + 1) (FramedLabel (k + n) n)}

/-- The slope class lies in the step. -/
theorem IsSlopeStep.isInFiltration (h : IsSlopeStep g j J) :
    (slopeData g J).IsInFiltration (j + 1) :=
  h.elim (fun h ↦ h.succ _) fun h ↦ (CriticalData.isInFiltration_succ _).2 h.1

/-- A product reads the rows in the changed vectors. -/
theorem rowVectors_mul (g h : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (F : Fin (n + 1) → Fin (k + n) → ℝ) :
    rowVectors (g * h) F = rowVectors g fun i ↦ h *ᵥ F i := by
  funext i
  simp only [rowVectors, Matrix.mulVec_mulVec]

/-- A positive factor of the height does not matter. -/
theorem IsSlopeStep.of_smul {c : ℝ} (hc : 0 < c)
    (hH : ∀ u v, J'.hessian u v = c * J.hessian u v) (hC : ∀ u, J'.cubic u = c * J.cubic u)
    (hl : J'.label = J.label) (h : IsSlopeStep g j J) : IsSlopeStep g j J' := by
  have hl' : (slopeData g J').label = (slopeData g J).label := congrArg Prod.fst hl
  have hS : ∀ u a, (slopeData g J').slope u a = (slopeData g J).slope u a := fun u a ↦ by
    simp only [slopeData, hl]
  have hinv := fun i ↦ isScaleInvariant_isInFiltration i (slopeData g J) (slopeData g J') c hc
    hH hC hl'
  refine h.imp (hinv j) fun ⟨ha, hm, hb⟩ ↦ ⟨(CriticalData.isInFiltration_succ _).1
    (hinv (j + 1) ((CriticalData.isInFiltration_succ _).2 ha)), fun hj P hP u hu hneg ↦ ?_,
    fun i hi ↦ ?_⟩
  · refine (hm hj P (CriticalData.isNegativeProjection_of_smul_hessian (J := slopeData g J)
      (J' := slopeData g J') hc hH hP) u hu ?_).trans_eq ?_
    · exact nonpos_of_mul_nonpos_right (hH u u ▸ hneg : c * J.hessian u u ≤ 0) hc
    · simp only [CriticalData.morsePairing, hS, hl']
  · intro hle hn P hP
    obtain ⟨hb₁, hb₂⟩ := hb i hi hle hn P (CriticalData.isNegativeProjection_of_smul_hessian
      (J := slopeData g J) (J' := slopeData g J') hc hH hP)
    refine ⟨fun u hu hneg ht ↦ (hb₁ u hu ?_ ?_).trans_eq ?_, fun v hv h₁ hker ↦ ?_⟩
    · exact nonpos_of_mul_nonpos_right (hH u u ▸ hneg : c * J.hessian u u ≤ 0) hc
    · simpa only [CriticalData.IsTimed, hl'] using ht
    · simp only [CriticalData.morsePairing, hS, hl']
    · have hker' : ∀ w, J.hessian v w = 0 := fun w ↦
        (mul_eq_zero.1 ((hH v w).symm.trans (hker w))).resolve_left hc.ne'
      rw [hS, show (slopeData g J').cubic v = c * (slopeData g J).cubic v from hC v, mul_left_comm]
      exact mul_pos hc (hb₂ v hv h₁ hker')

/-- The jet with the slopes of the recorded vectors after the matrix. -/
def slopeJet (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (z : CriticalJet (n + 1) (FramedLabel (k + n) n)) : CriticalJet (n + 1) :=
  (z.1, z.2.1, frameMap (rowVectors g z.2.2.2.2), z.2.2.2.1)

/-- It is continuous in matrix and jet. -/
theorem continuous_slopeJet {X : Type*} [TopologicalSpace X]
    {g : X → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {z : X → CriticalJet (n + 1) (FramedLabel (k + n) n)} (hg : Continuous g)
    (hz : Continuous z) : Continuous fun x ↦ slopeJet (g x) (z x) := by
  have hR : Continuous fun x ↦ rowVectors (g x) (z x).2.2.2.2 := by
    refine continuous_pi fun i ↦ continuous_pi fun a ↦ ?_
    induction a using Fin.lastCases with
    | last => simpa [rowVectors] using continuous_const
    | cast a =>
      simp only [rowVectors, Fin.snoc_castSucc]
      fun_prop
  have hF : Continuous fun x ↦ frameMap (rowVectors (g x) (z x).2.2.2.2) := by
    simp only [frameMap]
    exact continuous_finsetSum _ fun i _ ↦
      (ContinuousLinearMap.smulRightL ℝ _ _ _).continuous.comp ((continuous_apply i).comp hR)
  exact hz.fst.prodMk (hz.snd.fst.prodMk (hF.prodMk hz.snd.snd.snd.fst))

/-- The jets with a slope form an open set. -/
theorem isOpen_setOf_hasSlope (j : ℕ) :
    IsOpen {z : CriticalJet (n + 1) | HasSlope j (ofJet z)} := by
  refine (Generation.isOpen_isMorseSlope j).inter ?_
  rcases j with - | i
  · simp only [Nat.succ_ne_zero, IsEmpty.forall_iff, implies_true]
    exact isOpen_univ
  simp only [Nat.add_right_cancel_iff, forall_eq]
  exact CriticalData.isOpen_isFoldSlope i

/-- **The slope classes are open conditions.** -/
theorem isOpenCondition_isSlopeStep (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ) :
    IsOpenCondition (IsSlopeStep g j) := by
  let sj : SymmetricJet (n + 1) (FramedLabel (k + n) n) → SymmetricJet (n + 1) :=
    fun z ↦ ⟨slopeJet g z.1, z.2⟩
  have hsj : Continuous sj :=
    (continuous_slopeJet continuous_const continuous_subtype_val).subtype_mk _
  refine ⟨((Generation.isOpenCondition_isInFiltration j).isOpen.preimage hsj).union
    (((Generation.isOpenCondition_isAllowed j).isOpen.preimage hsj).inter
      ((isOpen_setOf_hasSlope j).preimage (continuous_subtype_val.comp hsj))), ?_⟩
  intro z z' hs h₁ h₂ hc h
  have h₂' : (slopeJet g z').2.2 = (slopeJet g z).2.2 := by simp only [slopeJet, h₂]
  have key : ∀ {Q : CriticalData (n + 1) → Prop}, IsKernelDetermined Q →
      Q (slopeData g (ofJet z)) → Q (slopeData g (ofJet z')) :=
    fun hQ ↦ hQ (slopeJet g z) (slopeJet g z') hs h₁ h₂' hc
  refine h.imp (key (Generation.isOpenCondition_isInFiltration j).isKernelDetermined) fun h ↦
    ⟨key (Generation.isOpenCondition_isAllowed j).isKernelDetermined h.1,
      key (Generation.isKernelDetermined_isMorseSlope j) h.2.1,
      fun i hi ↦ key (CriticalData.isKernelDetermined_isFoldSlope i) (h.2.2 i hi)⟩

/-- A nonnegative function which is positive with a positive multiple of a second, where it
vanishes on a compact set, is so for all small multiples. -/
private theorem exists_pos_add_mul {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) (ha₀ : ∀ x, 0 ≤ a x)
    (hab : ∀ x ∈ K, a x = 0 → 0 < b x) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, 0 < a x + ε * b x := by
  have h := hK.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε x ↦ 0 < ε → 0 < a x + ε * b x) fun x hx ↦ ?_
  swap
  · rcases (ha₀ x).lt_or_eq with hpos | hzero
    · have hc : Continuous fun p : ℝ × X ↦ a p.2 + p.1 * b p.2 := by fun_prop
      exact ((hc.tendsto' (0, x) (a x) (by simp)).eventually (eventually_gt_nhds hpos)).mono
        fun _ h _ ↦ h
    · have hc : Continuous fun p : ℝ × X ↦ b p.2 := by fun_prop
      exact ((hc.tendsto (0, x)).eventually (eventually_gt_nhds (hab x hx hzero.symm))).mono
        fun p h hp ↦ add_pos_of_nonneg_of_pos (ha₀ _) (mul_pos hp h)
  obtain ⟨ε, hε, hε₀⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, hε₀, fun x hx ↦ hε x hx hε₀⟩

/-- At a birth some slope meets the slope conditions there. -/
private theorem exists_slope_of_isBirth {J : CriticalData (n + 1)} {i : ℕ} (hJ : J.IsRegular)
    (hJc : Continuous fun u ↦ J.hessian u u) (hb : J.IsBirth i) :
    ∃ T : Generation.Coord (n + 1) →L[ℝ] Generation.Coord (n + 1),
      CriticalData.IsMorseSlope { J with slope := T } (i + 1) ∧
        CriticalData.IsFoldSlope { J with slope := T } i := by
  obtain ⟨hlt, M, P, z, hM, hMneg, hP, hpos, hlin, hz, hzero, hone, hcub⟩ :=
    (CriticalData.isBirth_iff hJ).1 hb
  have hj : i ≤ n := Nat.lt_succ_iff.1 hlt
  set d := z - M *ᵥ z with hd
  have hPM : P * M = M := hP.mul_eq_of_isPositiveOff hM hpos
  have hMP : M * P = M := by
    simpa [transpose_mul, hM.transpose_eq, hP.transpose_eq] using congrArg transpose hPM
  have hMd : M *ᵥ d = 0 := by rw [hd, mulVec_sub, mulVec_mulVec, hM.mul_self, sub_self]
  have hd0 : d ≠ 0 := fun e ↦ by
    have h0 := hJ.cubic_smul 0 0
    rw [smul_zero] at h0
    rw [e, h0] at hcub
    simp at hcub
  have hPd : P *ᵥ d = d := by rw [hd, mulVec_sub, mulVec_mulVec, hPM, hz]
  have hE : ∀ w, P *ᵥ w = M *ᵥ w + ((d ⬝ᵥ d)⁻¹ * (d ⬝ᵥ w)) • d := fun w ↦ by
    have hE' : (P - M)ᵀ = P - M := by rw [transpose_sub, hP.transpose_eq, hM.transpose_eq]
    rw [← CriticalData.lineProjection_mulVec, ← CriticalData.eq_lineProjection hE'
      (by simp [Matrix.mul_sub, Matrix.sub_mul, hP.mul_self, hM.mul_self, hPM, hMP])
      (by rw [trace_sub, hP.trace_eq, hM.trace_eq]; push_cast; ring) hd0
      (by rw [sub_mulVec, hPd, hMd, sub_zero]), sub_mulVec, add_sub_cancel]
  let row : Fin i → Generation.Coord (n + 1) := fun r ↦ P *ᵥ J.label (r.castLE hlt.le)
  let a : Generation.Coord (n + 1) → ℝ := fun u ↦ ∑ r, (row r ⬝ᵥ u) ^ 2
  let b : Generation.Coord (n + 1) → ℝ := fun u ↦ (d ⬝ᵥ u) * (P *ᵥ J.label ⟨i, hlt⟩ ⬝ᵥ u)
  let K := Generation.unitVectors (n + 1) ∩ {u | J.hessian u u ≤ 0}
  have hK : IsCompact K :=
    Generation.isCompact_unitVectors.inter_right (isClosed_le hJc continuous_const)
  obtain ⟨ε, hε, hεK⟩ := exists_pos_add_mul hK (a := a) (b := b) (by fun_prop) (by fun_prop)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun u hu hau ↦ by
    have hu0 : u ≠ 0 := fun e ↦ by simpa [Generation.unitVectors, e] using hu.1
    have hPu : P *ᵥ u ≠ 0 :=
      IsNegativeProjection.mulVec_ne_zero hpos hu0 (hJ.hessian_eq u u ▸ hu.2)
    set t := (d ⬝ᵥ d)⁻¹ * (d ⬝ᵥ u) with ht
    set w := M *ᵥ u - t • (M *ᵥ z) with hw
    have hsplit : P *ᵥ u = t • z + w := by
      rw [hE, ← ht, hw, hd, smul_sub]
      abel
    have hwz : M *ᵥ w = w := by
      rw [hw, mulVec_sub, mulVec_smul, mulVec_mulVec, mulVec_mulVec, hM.mul_self]
    have hw0 : w = 0 := by
      rw [← hwz]
      refine Generation.mulVec_eq_zero_of_orthogonal hM hlin
        (fun r ↦ by rw [mulVec_mulVec, hM.mul_self]) fun r ↦ ?_
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).1 hau r
        (Finset.mem_univ r)
      rw [sq_eq_zero_iff, hP.dotProduct_comm_mulVec, hsplit, dotProduct_add, dotProduct_smul,
        hzero, smul_zero, zero_add] at h0
      rw [hM.dotProduct_comm_mulVec, hwz]
      exact h0
    have ht0 : t ≠ 0 := fun e ↦ hPu (by rw [hsplit, hw0, e, zero_smul, add_zero])
    have hlast : P *ᵥ J.label ⟨i, hlt⟩ ⬝ᵥ u = t := by
      rw [hP.dotProduct_comm_mulVec, hsplit, hw0, add_zero, dotProduct_smul, hone, smul_eq_mul,
        mul_one]
    have hdd := CriticalData.dotProduct_self_pos hd0
    have hdu : d ⬝ᵥ u = t * (d ⬝ᵥ d) := by rw [ht]; field_simp
    show 0 < (d ⬝ᵥ u) * _
    rw [hlast, hdu, mul_right_comm]
    exact mul_pos (mul_self_pos.2 ht0) hdd
  let R : Fin (i + 1) → Generation.Coord (n + 1) := Fin.snoc row (ε • d)
  have hpair : ∀ hn : 0 < n, ∀ u, u ≠ 0 → J.hessian u u ≤ 0 → J.IsTimed hj P u →
      0 < CriticalData.morsePairing { J with slope := rowSlope R } (Nat.succ_le_succ hj) P u := by
    intro hn u hu hneg htime
    obtain ⟨s, hs, hsu⟩ := Generation.exists_smul_mem_unitVectors hu
    have hsneg : J.hessian (s • u) (s • u) ≤ 0 := by
      rw [hJ.hessian_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← hJ.hessian_eq]
      exact mul_nonpos_of_nonneg_of_nonpos hs.le (mul_nonpos_of_nonneg_of_nonpos hs.le hneg)
    have h := hεK (s • u) ⟨hsu, hsneg⟩
    have hab : a (s • u) + ε * b (s • u) = s ^ 2 * (a u + ε * b u) := by
      simp only [a, b, dotProduct_smul, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      ring
    rw [hab] at h
    refine (pos_of_mul_pos_right h (sq_nonneg s)).trans_eq ?_
    simp only [CriticalData.morsePairing, Fin.sum_univ_castSucc, a, b]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_) ?_
    · show (row r ⬝ᵥ u) ^ 2 = rowSlope R u (rowDir r.castSucc) * (row r ⬝ᵥ u)
      by_cases hr : i + 1 ≤ n + r
      · rw [Generation.rowSlope_apply_rowDir R hr, show R r.castSucc = row r from
          Fin.snoc_castSucc _ _ _, sq]
      · have h0 : row r ⬝ᵥ u = 0 := by
          simpa [row] using htime r.castSucc (by simpa using not_le.1 hr)
        rw [h0, sq, mul_zero, mul_zero]
    · rw [Generation.rowSlope_apply_rowDir R (by simp only [Fin.val_last]; omega),
        show R (Fin.last i) = ε • d from Fin.snoc_last _ _, smul_dotProduct, smul_eq_mul, mul_assoc]
      rfl
  refine ⟨rowSlope R, fun hk Q hQ u hu hneg ↦ ?_, fun _ hn Q hQ ↦ ?_⟩
  · obtain rfl : Q = P := hP.eq_of_isPositiveOff hQ hpos
    exact hpair (i.succ_pos.trans_le hk) u hu hneg fun r hr ↦ absurd hr (by omega)
  obtain rfl : Q = P := hP.eq_of_isPositiveOff hQ hpos
  refine ⟨fun u hu hneg ht ↦ hpair hn u hu hneg ht, fun v hQv hv hker ↦ ?_⟩
  obtain ⟨-, -, -, -, M', hM', hneg', -, -, hline, -⟩ :=
    Generation.exists_birth_splitting hJ (Or.inr ⟨i, i.lt_succ_self, hb⟩) hQ hQv hv hker
  obtain rfl := hM'.eq_of_isNegativeOn hM hneg'
  have hdv : d = (v ⬝ᵥ z) • v := by
    have h := hline z
    rw [hz] at h
    rw [hd, sub_eq_iff_eq_add', ← h]
  rw [hdv, hJ.cubic_smul] at hcub
  have h2 : 0 < (v ⬝ᵥ z) * J.cubic v := by
    refine pos_of_mul_pos_right (a := (v ⬝ᵥ z) ^ 2) ?_ (sq_nonneg _)
    linear_combination hcub
  show 0 < rowSlope R v (rowDir (Fin.last i)) * J.cubic v
  rw [Generation.rowSlope_apply_rowDir R (by simp only [Fin.val_last]; omega),
    show R (Fin.last i) = ε • d from Fin.snoc_last _ _, hdv, smul_dotProduct, smul_dotProduct, hv]
  simp only [smul_eq_mul, mul_one]
  linear_combination mul_pos hε h2

/-- At the middle of a step the framing rows pair positively where the untimed one vanishes. -/
private theorem pairing_pos_of_isBeforeBirths {J : CriticalData (n + 1)} {i : ℕ}
    (hJ : J.IsRegular) (hb : J.IsBeforeBirths (i + 1)) (hi : i ≤ n)
    {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hP : IsNegativeProjection J.hessianMatrix (i + 1) P) {u : Generation.Coord (n + 1)}
    (hu : u ≠ 0) (hneg : J.hessian u u ≤ 0) (ht : J.IsTimed hi P u) :
    0 < CriticalData.morsePairing { J with slope := rowSlope (J.framingRows (i + 1)) }
      (Nat.succ_le_succ hi) P u := by
  obtain ⟨hkn, M, hM, -, hpos, hlin⟩ :=
    (CriticalData.isMorse_iff hJ).1 (Generation.isMorse_of_isBeforeBirths hJ hb hP)
  obtain rfl := hM.eq_of_isPositiveOff hP hpos
  rw [hJ.hessian_eq] at hneg
  have hterm : ∀ r : Fin (i + 1), rowSlope (J.framingRows (i + 1)) u (rowDir r) *
      (P *ᵥ J.label (r.castLE hkn) ⬝ᵥ u) = (P *ᵥ J.label (r.castLE hkn) ⬝ᵥ u) ^ 2 := fun r ↦ by
    by_cases hr : i + 1 ≤ n + r
    · rw [Generation.rowSlope_apply_rowDir _ hr, CriticalData.framingRows_eq hkn,
        CriticalData.framingProjection_eq hP (Or.inr hpos), sq]
    · rw [ht r (not_le.1 hr), mul_zero, sq, mul_zero]
  refine lt_of_lt_of_eq (lt_of_le_of_ne (Finset.sum_nonneg fun r _ ↦ sq_nonneg _) fun h0 ↦ ?_)
    (Finset.sum_congr rfl fun r _ ↦ (hterm r).symm)
  refine IsNegativeProjection.mulVec_ne_zero hpos hu hneg
    (Generation.mulVec_eq_zero_of_orthogonal hP hlin
      (fun r ↦ by rw [mulVec_mulVec, hP.mul_self]) fun r ↦ ?_)
  exact sq_eq_zero_iff.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).1 h0.symm r (Finset.mem_univ r))

/-- Every datum allowed at the step has some slope with the slope conditions. -/
theorem exists_hasSlope (z : SymmetricJet (n + 1)) (h : (ofJet z.1).IsAllowed j) :
    ∃ T : Generation.Coord (n + 1) →L[ℝ] Generation.Coord (n + 1),
      HasSlope j { ofJet z.1 with slope := T } := by
  have hJ := Generation.isRegular_ofJet z
  by_cases hb : (ofJet z.1).IsBeforeBirths j
  · refine ⟨_, Generation.isMorseSlope_rowSlope hJ hb, fun i hi hle hn P hP ↦
      ⟨fun u hu hneg ht ↦ ?_, fun v hPv hv hker ↦ ?_⟩⟩
    · subst hi
      exact pairing_pos_of_isBeforeBirths hJ hb hle hP hu hneg ht
    subst hi
    obtain ⟨hbi, -⟩ := Generation.exists_birth_splitting hJ h hP hPv hv hker
    exact absurd (hbi.index_lt_of_isBeforeBirths hJ hb) (lt_irrefl _)
  · rcases h with ⟨i, hi, hm⟩ | ⟨i, hi, hbi⟩
    · exact absurd (Or.inl ⟨i, hi, hm⟩) hb
    obtain rfl : i + 1 = j := le_antisymm hi (not_lt.1 fun hlt ↦ hb (Or.inr ⟨i, hlt, hbi⟩))
    obtain ⟨T, hT₁, hT₂⟩ := exists_slope_of_isBirth hJ
      (by simp only [ofJet]; fun_prop) hbi
    refine ⟨T, hT₁, fun i' hi' ↦ ?_⟩
    obtain rfl : i' = i := Nat.add_right_cancel hi'
    exact hT₂

/-- Invertible matrices are dense. -/
private theorem exists_det_ne_zero {U : Set (Matrix (Fin m) (Fin m) ℝ)} (hU : IsOpen U)
    {g : Matrix (Fin m) (Fin m) ℝ} (hg : g ∈ U) : ∃ h ∈ U, h.det ≠ 0 := by
  have hV : IsOpen {t : ℝ | Matrix.scalar (Fin m) t - -g ∈ U} :=
    hU.preimage (by simp only [Matrix.scalar_apply]; fun_prop)
  obtain ⟨t, ht, hroot⟩ := ((infinite_of_mem_nhds (0 : ℝ) (hV.mem_nhds
    (by simpa using hg))).sdiff ((-g).charpoly.finite_setOfPred_isRoot
      (Matrix.charpoly_monic _).ne_zero)).nonempty
  exact ⟨_, ht, fun e ↦ hroot (show (-g).charpoly.eval t = 0 by rw [Matrix.eval_charpoly, e])⟩

/-- **Countably many slope classes exhaust a step** where the recorded vectors are independent. -/
theorem exists_countable_isSlopeStep (k n : ℕ) :
    ∃ D : Set (Matrix (Fin (k + n)) (Fin (k + n)) ℝ), D.Countable ∧ D.Nonempty ∧
      (∀ g ∈ D, 0 < g.det) ∧ ∀ (j : ℕ) (z : SymmetricJet (n + 1) (FramedLabel (k + n) n)),
        (slopeData 1 (ofJet z.1)).IsInFiltration (j + 1) → LinearIndependent ℝ z.1.2.2.2.2 →
          ∃ g ∈ D, IsSlopeStep g j (ofJet z.1) := by
  classical
  have : SecondCountableTopology (Matrix (Fin (k + n)) (Fin (k + n)) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin (k + n) → Fin (k + n) → ℝ))
  obtain ⟨D, hD, hdense⟩ :=
    TopologicalSpace.exists_countable_dense (Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
  refine ⟨D ∩ {g | 0 < g.det}, hD.mono inter_subset_left, ?_, fun _ h ↦ h.2,
    fun j z hz hF ↦ ?_⟩
  · exact hdense.exists_mem_open (isOpen_lt continuous_const (continuous_id.matrix_det))
      ⟨1, by simp⟩
  have ha : ∀ g, (slopeData g (ofJet z.1)).IsAllowed j := fun g ↦
    CriticalData.IsAllowed.congr (J := slopeData 1 (ofJet z.1)) rfl rfl (fun _ _ ↦ rfl)
      ((CriticalData.isInFiltration_succ _).1 hz)
  let U := {g | HasSlope j (slopeData g (ofJet z.1))}
  have hUopen : IsOpen U := (isOpen_setOf_hasSlope j).preimage
    (f := fun g ↦ slopeJet g z.1) (continuous_slopeJet continuous_id continuous_const)
  obtain ⟨T, hT⟩ := exists_hasSlope (⟨slopeJet 1 z.1, z.2⟩ : SymmetricJet (n + 1)) (ha 1)
  let y : Fin (n + 1) → Fin (k + n) → ℝ :=
    fun i ↦ Fin.append 0 fun a : Fin n ↦ T (Pi.single i 1) a.castSucc
  obtain ⟨L, hL⟩ := LinearMap.exists_extend ((Basis.span hF).constr ℝ y)
  have hLF : ∀ i, L (z.1.2.2.2.2 i) = y i := fun i ↦ by
    have h := DFunLike.congr_fun hL (Basis.span hF i)
    rwa [LinearMap.comp_apply, Submodule.subtype_apply, Basis.constr_basis,
      Basis.span_apply] at h
  have hLU : LinearMap.toMatrix' L ∈ U := by
    have hrow : ∀ u (a : Fin n), T u a.castSucc =
        frameMap (rowVectors (LinearMap.toMatrix' L) z.1.2.2.2.2) u a.castSucc := fun u a ↦ by
      rw [frameMap_apply, Finset.sum_apply]
      conv_lhs => rw [pi_eq_sum_univ' u, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [rowVectors, Pi.smul_apply, Fin.snoc_castSucc, LinearMap.toMatrix'_mulVec, hLF, y,
        Fin.append_right, map_smul]
    exact ⟨Generation.isMorseSlope_congr _ hrow hT.1,
      fun i hi ↦ CriticalData.isFoldSlope_congr hrow (hT.2 i hi)⟩
  obtain ⟨g, hgU, hg⟩ := exists_det_ne_zero hUopen hLU
  obtain ⟨g', hg'U, hg'⟩ : ∃ g' ∈ U, 0 < g'.det := by
    rcases hg.lt_or_gt with hlt | hgt
    swap
    · exact ⟨g, hgU, hgt⟩
    have hk : 0 < k := by
      have := hF.fintype_card_le_finrank
      simp only [Fintype.card_fin, finrank_fin_fun] at this
      omega
    let i₀ : Fin (k + n) := Fin.castAdd n ⟨0, hk⟩
    let d : Fin (k + n) → ℝ := Function.update 1 i₀ (-1)
    refine ⟨Matrix.diagonal d * g, ?_, ?_⟩
    · have hrow : rowVectors (Matrix.diagonal d * g) z.1.2.2.2.2 =
          rowVectors g z.1.2.2.2.2 := by
        funext i
        simp only [rowVectors, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
        refine congrArg (Fin.snoc · 0) (funext fun a ↦ ?_)
        rw [show d (Fin.natAdd k a) = 1 from Function.update_of_ne
          (fun e ↦ by simp [i₀, Fin.ext_iff, hk.ne'] at e) _ _, one_mul]
      simpa only [U, mem_ofPred_eq, slopeData, ofJet, hrow] using hgU
    · rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i₀)]
      simpa using hlt
  obtain ⟨g'', hg''D, hg''U, hg''⟩ := hdense.exists_mem_open
    (hUopen.inter (isOpen_lt continuous_const (continuous_id.matrix_det)))
    ⟨g', hg'U, hg'⟩
  exact ⟨g'', ⟨hg''D, hg''⟩, Or.inr ⟨ha g'', hg''U⟩⟩

end TangleGeneral.Higher
