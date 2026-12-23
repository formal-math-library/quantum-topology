import Canon.TangleGeneral.Higher.Proofs.Birth.ContractData
import Canon.TangleGeneral.Higher.Proofs.Birth.RowScale
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothDataNear
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightClass
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightFrameMember
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightKeep

/-!
# The data along the axes of the members of straight moves

At every time of a straight move the data along the axis of a member have, in an orthonormal frame
of the plane, the form of the time plus the second derivative of the profile times the square of
the row of the axis as Hessian.  The second derivatives with which they are, at all times and in all
frames, in the class form an open set natural in the frame, which contains zero where the marks
have covectors which project to the rows.  A factor of the form allows that multiple of them, so a
large enough one keeps all the data in the class, for marks whose product is the standard one in
the coordinates of the frame.

## Main definitions

* `TangleGeneral.Higher.StraightFrame.boundSet`: **the allowed second derivatives.**

## Main results

* `TangleGeneral.Higher.IsStraightFrame.isOpen_boundSet`, `mem_boundSet_zero_of_axis_pos`: open,
  with zero.
* `TangleGeneral.Higher.StraightFrame.mem_boundSet_congr`: naturality.
* `TangleGeneral.Higher.IsStraightFrame.exists_chart_straightData`: the charts along the axes.
* `TangleGeneral.Higher.IsStraightFrame.exists_chart_hasAxisDataAt`: **the data along the axes of
  the members.**
-/

open Matrix Set Filter HigherBord CobordismGeneral
open CobordismGeneral.Generation (Coord axisJet axisJet_hessian axisJet_cubic rowDir)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ}

/-- The clocks only run over the unit time. -/
theorem pieceClock_projIcc {j : ℕ} (hj : j ≤ 2) (τ : ℝ) :
    pieceClock j (projIcc 0 1 zero_le_one τ) = pieceClock j τ := by
  have hj' : (j : ℝ) ≤ 2 := by exact_mod_cast hj
  rcases le_total τ 0 with h | h
  · rw [projIcc_of_le_left _ h]
    exact (pieceClock_zero j).trans
      (Real.smoothTransition.zero_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) j])).symm
  rcases le_total 1 τ with h' | h'
  · rw [projIcc_of_right_le _ h']
    exact (pieceClock_one hj).trans
      (Real.smoothTransition.one_of_one_le (by linarith)).symm
  · rw [projIcc_of_mem _ ⟨h, h'⟩]

namespace StraightFrame

/-- The labels of the data in a frame of horizontal coordinates, from covectors and weights. -/
def frameLabels (F : StraightFrame k n i l) (u : Fin (l + 1) → ℝ)
    (ℓ : Fin (n + 1) → Fin (k + n) → ℝ) (t : Fin (k + (n + 1)) → ℝ)
    (E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ) : FramedLabel (k + n) n :=
  (fun a b ↦ ℓ a ⬝ᵥ Eᵀ b, fun b r ↦ Real.exp (t r.castSucc / 2) * F.lift u (Eᵀ b) r)

/-- A factor of the form and the weight is one of the forms on the way. -/
theorem formAt_of_smul {F F₁ : StraightFrame k n i l} {u : Fin (l + 1) → ℝ} {m : ℝ}
    (hrows : F₁.rows u = F.rows u) (haxis : F₁.axis u = F.axis u) (hscale : F₁.scale u = F.scale u)
    (hform : F₁.form u = m • F.form u) (hweight : F₁.weight u = m * F.weight u) (τ : ℝ) :
    F₁.formAt τ u = m • F.formAt τ u := by
  simp only [formAt, straightPathForm, hrows, haxis, hscale, hform, hweight, smul_add, smul_smul]
  ring_nf

variable {ι : Type*} {ax : Fin (k + n)} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {ℓ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ} {t : ExtSimplex l → Fin (k + (n + 1)) → ℝ}

variable (ax g ℓ t) in
/-- **The second derivatives allowed at a parameter**: with them the data in all frames of the
plane are, at all times, in the class of births of index `i`. -/
def boundSet (F : StraightFrame k n i l) : Set (ExtSimplex l × ℝ) :=
  {q | ∀ (τ : ℝ) (E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ), Eᵀ * E = 1 →
    (∀ b, F.plane q.1.1 (F.lift q.1.1 (Eᵀ b)) = F.lift q.1.1 (Eᵀ b)) →
    ∀ J : CriticalData (n + 1) (FramedLabel (k + n) n),
      (∀ u w, J.hessian u w = (E *ᵥ u) ⬝ᵥ F.formAt τ q.1.1 *ᵥ (E *ᵥ w) +
        q.2 * (F.lift q.1.1 (E *ᵥ u) ax * F.lift q.1.1 (E *ᵥ w) ax)) →
      (∀ u, J.cubic u = F.lift q.1.1 (E *ᵥ u) ax ^ 3) →
      J.label = F.frameLabels q.1.1 (ℓ q.1) (t q.1) E → IsPairClass g i J}

/-- **It depends at each parameter on the fields, covectors and weights there alone.** -/
theorem mem_boundSet_congr {m : ℕ} {F : StraightFrame k n i l} {F' : StraightFrame k n i m}
    {ℓ' : ExtSimplex m → Fin (n + 1) → Fin (k + n) → ℝ}
    {t' : ExtSimplex m → Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l} {s' : ExtSimplex m} (c : ℝ)
    (hF : F'.fixed s'.1 = F.fixed s.1) (hℓ : ℓ' s' = ℓ s) (ht : t' s' = t s) :
    (s', c) ∈ F'.boundSet ax g ℓ' t' ↔ (s, c) ∈ F.boundSet ax g ℓ t := by
  have e₁ : F'.plane s'.1 = F.plane s.1 := congrArg (fun G ↦ G.plane 0) hF
  have e₂ : F'.lift s'.1 = F.lift s.1 := congrArg (fun G ↦ G.lift 0) hF
  have e₃ : ∀ τ, F'.formAt τ s'.1 = F.formAt τ s.1 := fun τ ↦
    congrArg (fun G ↦ G.formAt τ 0) hF
  simp only [boundSet, mem_ofPred_eq, frameLabels, e₁, e₂, e₃, hℓ, ht]

/-- **The data with a factor of the form** are in the class when their second derivative over the
factor is allowed. -/
theorem isPairClass_of_mem_boundSet {F : StraightFrame k n i l} {s : ExtSimplex l} {τ c m a : ℝ}
    (hc : (s, c / m) ∈ F.boundSet ax g ℓ t) (hm : 0 < m) (ha : 0 < a)
    {E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ} (hE : Eᵀ * E = 1)
    (hEP : ∀ b, F.plane s.1 (F.lift s.1 (Eᵀ b)) = F.lift s.1 (Eᵀ b))
    {J : CriticalData (n + 1) (FramedLabel (k + n) n)}
    (hH : ∀ u w, J.hessian u w = m * ((E *ᵥ u) ⬝ᵥ F.formAt τ s.1 *ᵥ (E *ᵥ w)) +
      c * (F.lift s.1 (E *ᵥ u) ax * F.lift s.1 (E *ᵥ w) ax))
    (hC : ∀ u, J.cubic u = a * F.lift s.1 (E *ᵥ u) ax ^ 3)
    (hlabel : J.label = F.frameLabels s.1 (ℓ s) (t s) E) : IsPairClass g i J := by
  let J₀ : CriticalData (n + 1) (FramedLabel (k + n) n) :=
    { J with
      hessian := fun u w ↦ m⁻¹ * J.hessian u w
      cubic := fun u ↦ a⁻¹ * J.cubic u }
  have h₀ : IsPairClass g i J₀ := hc τ E hE hEP J₀ (fun u w ↦ by
    show m⁻¹ * J.hessian u w = _
    rw [hH]
    field_simp) (fun u ↦ by
    show a⁻¹ * J.cubic u = _
    rw [hC, inv_mul_cancel_left₀ ha.ne']) hlabel
  refine IsPairClass.congr_sign
    (J := { J₀ with hessian := fun u w ↦ m * J₀.hessian u w, cubic := fun u ↦ m * J₀.cubic u })
    (fun u w ↦ ?_) rfl (fun v b _ hb ↦ ?_) (h₀.of_smul hm (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl)
  · show J.hessian u w = m * (m⁻¹ * J.hessian u w)
    rw [mul_inv_cancel_left₀ hm.ne']
  · replace hb : 0 < b * (m * (a⁻¹ * J.cubic v)) := hb
    rw [show b * J.cubic v = a / m * (b * (m * (a⁻¹ * J.cubic v))) by field_simp]
    exact mul_pos (div_pos ha hm) hb

end StraightFrame

namespace IsStraightFrame

variable {ι : Type*} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F)
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {ax : Fin (k + n)}
  {ℓ : ExtSimplex l → Fin (n + 1) → Fin (k + n) → ℝ} {t : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
include h

/-- **A frame of a plane orthonormal for a product fixes its coordinates.** -/
theorem mulVec_frame {s : ExtSimplex l} {E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ}
    {W : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} (hE : Eᵀ * W * E = 1)
    (hEP : ∀ b, F.plane s.1 (F.lift s.1 (Eᵀ b)) = F.lift s.1 (Eᵀ b)) {y : Fin (k + n) → ℝ}
    (hy : F.plane s.1 (F.lift s.1 y) = F.lift s.1 y) : E *ᵥ (Eᵀ *ᵥ (W *ᵥ y)) = y := by
  let V := (LinearMap.range (F.plane s.1).toLinearMap).map (F.read s.1).toLinearMap
  have hread : Function.Injective (F.read s.1) :=
    Function.LeftInverse.injective (h.lift_read s.1)
  have hV : Module.finrank ℝ V = n + 1 := by
    rw [← h.isPlaneField.finrank_range s]
    exact ((Submodule.equivMapOfInjective _ hread _).symm).finrank_eq
  have hinj : Function.Injective E.mulVecLin := fun x y e ↦ by
    have := congrArg ((Eᵀ * W) *ᵥ ·) (show E *ᵥ x = E *ᵥ y from e)
    simpa [mulVec_mulVec, hE] using this
  have hle : LinearMap.range E.mulVecLin ≤ V := by
    rw [Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact ⟨_, ⟨_, hEP b⟩, h.read_lift _ _⟩
  have heq : LinearMap.range E.mulVecLin = V := Submodule.eq_of_le_of_finrank_eq hle <| by
    rw [LinearMap.finrank_range_of_inj hinj, hV, Module.finrank_fin_fun]
  obtain ⟨u, hu⟩ : y ∈ LinearMap.range E.mulVecLin := heq ▸ ⟨_, ⟨_, hy⟩, h.read_lift _ _⟩
  rw [← show E *ᵥ u = y from hu, mulVec_mulVec _ W, mulVec_mulVec _ Eᵀ, ← Matrix.mul_assoc, hE,
    one_mulVec]

/-- **A frame of a plane fixes the span of the rows.** -/
theorem rows_mul_frame {s : ExtSimplex l} {E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ}
    (hE : Eᵀ * E = 1) (hEP : ∀ b, F.plane s.1 (F.lift s.1 (Eᵀ b)) = F.lift s.1 (Eᵀ b)) :
    F.rows s.1 * (E * Eᵀ) = F.rows s.1 := by
  have hE' : Eᵀ * (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) * E = 1 := by
    rw [Matrix.mul_one, hE]
  have ht : E * Eᵀ * (F.rows s.1)ᵀ = (F.rows s.1)ᵀ :=
    Matrix.ext_of_mulVec_single fun c ↦ by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      simpa using h.mulVec_frame hE' hEP (h.span_mem s (Pi.single c 1))
  exact transpose_injective (by
    rw [transpose_mul, transpose_mul, transpose_transpose, ht])

/-- **The allowed second derivatives are open.** -/
theorem isOpen_boundSet (hℓ : Continuous ℓ) (ht : Continuous t) :
    IsOpen (F.boundSet ax g ℓ t) := by
  let X := (ExtSimplex l × ℝ) × Matrix (Fin (k + n)) (Fin (n + 1)) ℝ
  let ρ : X → Fin (n + 1) → ℝ := fun x b ↦ F.lift x.1.1.1 (x.2ᵀ b) ax
  let Hm : X × ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun q ↦
    q.1.2ᵀ * F.formAt q.1.1.2 q.1.1.1.1 * q.1.2 + q.2 • vecMulVec (ρ q.1) (ρ q.1)
  let π : Fin (n + 1) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun b ↦ ContinuousLinearMap.proj b
  let row : X → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun x ↦ ∑ b, ρ x b • π b
  let j : X × ℝ → CriticalJet (n + 1) (FramedLabel (k + n) n) := fun q ↦
    (∑ a, ∑ b, Hm q a b • (π a).smulRight (π b),
      (row q.1).smulRight ((row q.1).smulRight (row q.1)), 0,
      F.frameLabels q.1.1.1.1 (ℓ q.1.1.1) (t q.1.1.1) q.1.2)
  have hhess : ∀ q u w, (j q).1 u w = u ⬝ᵥ Hm q *ᵥ w := fun q u w ↦ by
    simp [j, π, dotProduct, mulVec, Finset.mul_sum, mul_left_comm]
  have hcubj : ∀ q u, (j q).2.1 u u u = (ρ q.1 ⬝ᵥ u) ^ 3 := fun q u ↦ by
    simp [j, row, π, dotProduct]
    ring
  have hρ' : ∀ (x : X) u, ρ x ⬝ᵥ u = F.lift x.1.1.1 (x.2 *ᵥ u) ax := fun x u ↦ by
    rw [show x.2 *ᵥ u = ∑ b, u b • x.2ᵀ b from funext fun r ↦ by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]]
    simp [ρ, dotProduct, map_sum, Finset.sum_apply, mul_comm]
  have hval : ∀ (q : X × ℝ) u w, (j q).1 u w =
      (q.1.2 *ᵥ u) ⬝ᵥ F.formAt q.1.1.2 q.1.1.1.1 *ᵥ (q.1.2 *ᵥ w) +
        q.2 * (F.lift q.1.1.1.1 (q.1.2 *ᵥ u) ax * F.lift q.1.1.1.1 (q.1.2 *ᵥ w) ax) :=
    fun q u w ↦ by
      rw [hhess, ← hρ', ← hρ', ← dotProduct_restrict (F.formAt q.1.1.2 q.1.1.1.1) u w]
      simp only [Hm, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add,
        dotProduct_smul, smul_eq_mul, dotProduct_comm u (ρ q.1)]
      ring
  have hsymm : ∀ q u w, (j q).1 u w = (j q).1 w u := fun q u w ↦ by
    rw [hval, hval, dotProduct_mulVec, ← mulVec_transpose,
      (h.straightPath_mem q.1.1.2 q.1.1.1.1).2.1.symm, dotProduct_comm]
    ring
  have hs : Continuous fun x : X ↦ F.lift x.1.1.1 :=
    h.continuous_lift.comp (continuous_subtype_val.comp continuous_fst.fst)
  have hcol : ∀ b, Continuous fun x : X ↦ x.2ᵀ b := fun b ↦ continuous_pi fun r ↦
    continuous_snd.matrix_elem r b
  have hρ : Continuous ρ := continuous_pi fun b ↦
    (continuous_apply ax).comp (hs.clm_apply (hcol b))
  have hj : Continuous j := by
    have hH : Continuous Hm :=
      (((continuous_fst.snd.matrix_transpose).matrix_mul (h.continuous_formAt.comp
        ((continuous_subtype_val.comp continuous_fst.fst.fst).prodMk
          continuous_fst.fst.snd))).matrix_mul continuous_fst.snd).add
        (continuous_snd.smul ((hρ.comp continuous_fst).matrix_vecMulVec (hρ.comp continuous_fst)))
    have hrow : Continuous fun q : X × ℝ ↦ row q.1 :=
      continuous_finsetSum _ fun b _ ↦
        ((continuous_apply b).comp (hρ.comp continuous_fst)).smul continuous_const
    refine Continuous.prodMk (continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      (hH.matrix_elem a b).smul continuous_const) (Continuous.prodMk ?_ (continuous_const.prodMk
      (Continuous.prodMk (continuous_pi fun a ↦ continuous_pi fun b ↦ ?_)
        (continuous_pi fun b ↦ continuous_pi fun r ↦ ?_))))
    · exact ((ContinuousLinearMap.smulRightL ℝ _ _).continuous.comp hrow).clm_apply
        (((ContinuousLinearMap.smulRightL ℝ _ _).continuous.comp hrow).clm_apply hrow)
    · exact ((continuous_apply a).comp (hℓ.comp continuous_fst.fst.fst)).dotProduct
        ((hcol b).comp continuous_fst)
    · exact (Real.continuous_exp.comp (((continuous_apply r.castSucc).comp
        (ht.comp continuous_fst.fst.fst)).div_const 2)).mul
        ((continuous_apply r).comp ((hs.comp continuous_fst).clm_apply
          ((hcol b).comp continuous_fst)))
  let C : Set X := {x | x.2ᵀ * x.2 = 1 ∧
    ∀ b, F.plane x.1.1.1 (F.lift x.1.1.1 (x.2ᵀ b)) = F.lift x.1.1.1 (x.2ᵀ b)}
  have hC : IsClosed C := by
    simp only [C, ofPred_and, ofPred_forall]
    exact (isClosed_eq (continuous_snd.matrix_transpose.matrix_mul continuous_snd)
      continuous_const).inter (isClosed_iInter fun b ↦ isClosed_eq
        ((h.isPlaneField.contDiff.continuous.comp
          (continuous_subtype_val.comp continuous_fst.fst)).clm_apply (hs.clm_apply (hcol b)))
        (hs.clm_apply (hcol b)))
  have hO := (isOpenCondition_isPairClass g i).isOpen.preimage (hj.subtype_mk hsymm)
  have hbox : IsCompact (Icc (0 : ℝ) 1 ×ˢ univ.pi fun _ : Fin (k + n) ↦
      univ.pi fun _ : Fin (n + 1) ↦ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine isOpen_iff_mem_nhds.2 fun q₀ hq₀ ↦ ?_
  have hev : ∀ᶠ q in 𝓝 q₀, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ.pi fun _ : Fin (k + n) ↦
      univ.pi fun _ : Fin (n + 1) ↦ Icc (-1 : ℝ) 1,
      ((q.1, x.1), x.2) ∈ C → IsPairClass g i (ofJet (j (((q.1, x.1), x.2), q.2))) :=
    hbox.eventually_forall_of_forall_eventually fun x _ ↦ by
      have hc : Continuous fun y : (ExtSimplex l × ℝ) × ℝ × Matrix (Fin (k + n)) (Fin (n + 1)) ℝ ↦
          ((((y.1.1, y.2.1), y.2.2), y.1.2) : X × ℝ) :=
        ((continuous_fst.fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd).prodMk
          continuous_fst.snd
      by_cases hx : ((q₀.1, x.1), x.2) ∈ C
      · refine ((hc.tendsto (q₀, x)).eventually (hO.mem_nhds ?_)).mono fun _ hy _ ↦ hy
        exact hq₀ x.1 x.2 hx.1 hx.2 _ (fun u w ↦ hval (((q₀.1, x.1), x.2), q₀.2) u w)
          (fun u ↦ (hcubj (((q₀.1, x.1), x.2), q₀.2) u).trans
            (congrArg (· ^ 3) (hρ' ((q₀.1, x.1), x.2) u))) rfl
      · exact ((hc.fst.tendsto (q₀, x)).eventually (hC.isOpen_compl.mem_nhds hx)).mono
          fun _ hy hy' ↦ absurd hy' hy
  filter_upwards [hev] with q hq τ E hE hEP J hH hC' hlabel
  have hτ : F.formAt (projIcc 0 1 zero_le_one τ) q.1.1 = F.formAt τ q.1.1 := by
    simp [StraightFrame.formAt, pieceClock_projIcc]
  refine IsPairClass.congr_sign (fun u w ↦ ?_) hlabel (fun v b _ hb ↦ ?_)
    (hq ((projIcc 0 1 zero_le_one τ).1, E) ⟨(projIcc 0 1 zero_le_one τ).2,
      fun r _ b _ ↦ abs_le.1 ?_⟩ ⟨hE, hEP⟩)
  · rw [hH, ← hτ]
    exact (hval (((q.1, _), E), q.2) u w).symm
  · replace hb : 0 < b * (j (((q.1, (projIcc 0 1 zero_le_one τ).1), E), q.2)).2.1 v v v := hb
    rw [hcubj, hρ'] at hb
    rwa [hC']
  · have hsum : ∑ r, E r b * E r b = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hE b) b
    exact abs_le_one_iff_mul_self_le_one.2 ((Finset.single_le_sum
      (fun r _ ↦ mul_self_nonneg (E r b)) (Finset.mem_univ r)).trans_eq hsum)

/-- **Zero is allowed** where the rows are factors times the projections of the covectors, the
slopes with a time the inverse factors times those of the matrices after the weights and the axis
coordinate is positive where the last slope is. -/
theorem mem_boundSet_zero_of_axis_pos {s : ExtSimplex l} (hi : i ≤ n) (a₀ : ι)
    (hax : ∀ x, 0 < (R s.1 a₀ *ᵥ x) (Fin.last i) → 0 < F.lift s.1 x ax)
    {e : Fin (i + 1) → ℝ} (he : ∀ a, 0 < e a)
    (hrows : ∀ a : Fin (i + 1), rowProjection (F.rows s.1) *ᵥ
      ℓ s (a.castLE (Nat.succ_le_succ hi)) = (e a)⁻¹ • F.rows s.1 a)
    (hslope : ∀ a x (b : Fin (i + 1)), i + 1 ≤ n + (b : ℕ) →
      F.plane s.1 (F.lift s.1 x) = F.lift s.1 x →
      e b * (R s.1 a *ᵥ x) b = (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ fun r ↦
        Real.exp (t s r.castSucc / 2) * F.lift s.1 x r) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ)
          (rowDir b)) : (s, 0) ∈ F.boundSet ax g ℓ t := by
  intro τ E hE hEP J hH hC hlabel
  obtain ⟨hcone, hal, hsl⟩ := h.straightPath_mem τ s.1
  set v := straightPathAxis (F.rows s.1) (F.axis s.1) (pieceClock 1 τ)
  set B := diagonal e⁻¹ * F.rows s.1 with hBdef
  have he' : ∀ a, 0 < e⁻¹ a := fun a ↦ inv_pos.2 (he a)
  have hproj : rowProjection B = rowProjection (F.rows s.1) := rowProjection_diagonal_mul he'
  have hBE : B * (E * Eᵀ) = B := by rw [hBdef, Matrix.mul_assoc, h.rows_mul_frame hE hEP]
  have hrow : ∀ a, B a = (e a)⁻¹ • F.rows s.1 a := fun a ↦ funext fun c ↦ by
    simp [hBdef, Matrix.diagonal_mul]
  have hform : ∀ g' u w, (slopeData g' J).hessian u w =
      u ⬝ᵥ (Eᵀ * F.formAt τ s.1 * E) *ᵥ w := fun g' u w ↦ by
    show J.hessian u w = _
    rw [hH, dotProduct_restrict, zero_mul, add_zero]
  have hmat : ∀ g', (slopeData g' J).hessianMatrix = Eᵀ * F.formAt τ s.1 * E := fun g' ↦ by
    ext a b
    refine (hform g' _ _).trans ?_
    simp [Matrix.mulVec_single]
  refine isPairClass_straightData (fun g' ↦ ⟨by simpa [hmat] using hform g', ?_, fun c u ↦ ?_⟩)
    hE hBE (hal.diagonal_mul he') (isUnit_det_diagonal_mul he' (h.isUnit_det _)) hi
    (hproj ▸ (hcone a₀).1) (mem_slopeCone_diagonal_mul (hcone a₀) he').2.2 (hmat 1) ?_ (fun a ↦ ?_)
    (R := fun a ↦ diagonal e * R s.1 a) (fun a u b hb ↦ ?_)
    (fun a ↦ by simpa using isSlopeForm_diagonal_mul (hsl a) he')
    fun a ↦ by simpa using mem_slopeCone_diagonal_mul (hcone a) he'
  · rw [hmat, transpose_mul, transpose_mul, transpose_transpose, hal.symm, Matrix.mul_assoc]
  · show J.cubic (c • u) = c ^ 3 * J.cubic u
    simp [hC, mulVec_smul, mul_pow]
  · rw [hC, mulVec_transpose_of_span hBE (hproj ▸ (hcone a₀).1)]
    exact pow_pos (hax _ (hcone a₀).2.1) 3
  · rw [hlabel]
    show rowProjection (B * E) *ᵥ (fun b ↦ ℓ s (a.castLE _) ⬝ᵥ Eᵀ b) = (B * E) a
    have hPE : rowProjection B * (E * Eᵀ) = rowProjection B := by
      rw [rowProjection, Matrix.mul_assoc _ B, hBE]
    rw [show (fun b ↦ ℓ s (a.castLE _) ⬝ᵥ Eᵀ b) = Eᵀ *ᵥ ℓ s (a.castLE _) from
        funext fun b ↦ dotProduct_comm _ _,
      rowProjection_restrict hBE, mulVec_mulVec, Matrix.mul_assoc _ E, Matrix.mul_assoc Eᵀ,
      hPE, ← mulVec_mulVec, hproj, hrows, ← hrow]
    exact funext fun b ↦ by simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  · have hu : E *ᵥ u = ∑ c, u c • Eᵀ c := funext fun r ↦ by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    have hP : F.plane s.1 (F.lift s.1 (E *ᵥ u)) = F.lift s.1 (E *ᵥ u) := by
      simp [hu, map_sum, hEP]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, hslope a _ b hb hP]
    show _ = frameMap (rowVectors (g a) _) u (rowDir b)
    rw [frameMap_apply]
    induction (rowDir b : Fin (n + 1)) using Fin.lastCases with
    | last => simp [Finset.sum_apply, rowVectors]
    | cast c =>
      simp [Finset.sum_apply, rowVectors, hu, map_sum, mulVec, dotProduct, Finset.mul_sum,
        StraightFrame.frameLabels, hlabel, mul_left_comm]
      exact Finset.sum_comm

/-- **Zero is allowed** where moreover the axis coordinate is the last slope. -/
theorem mem_boundSet_zero {s : ExtSimplex l} (hi : i ≤ n) (a₀ : ι)
    (hax : ∀ x, F.lift s.1 x ax = (R s.1 a₀ *ᵥ x) (Fin.last i))
    {e : Fin (i + 1) → ℝ} (he : ∀ a, 0 < e a)
    (hrows : ∀ a : Fin (i + 1), rowProjection (F.rows s.1) *ᵥ
      ℓ s (a.castLE (Nat.succ_le_succ hi)) = (e a)⁻¹ • F.rows s.1 a)
    (hslope : ∀ a x (b : Fin (i + 1)), i + 1 ≤ n + (b : ℕ) →
      F.plane s.1 (F.lift s.1 x) = F.lift s.1 x →
      e b * (R s.1 a *ᵥ x) b = (Fin.snoc (fun c : Fin n ↦ (g a *ᵥ fun r ↦
        Real.exp (t s r.castSucc / 2) * F.lift s.1 x r) (Fin.natAdd k c)) 0 : Fin (n + 1) → ℝ)
          (rowDir b)) : (s, 0) ∈ F.boundSet ax g ℓ t :=
  h.mem_boundSet_zero_of_axis_pos hi a₀ (fun x hx ↦ (hax x).symm ▸ hx) he hrows hslope

/-- **The charts of the members along their axes**: coordinates of the plane in which the axis
coordinate is that of the chart, so the velocities are the lifts along the slope of the profile
and the Hessians the second derivative of the profile and the form of the time. -/
theorem exists_chart_straightData {p : Fin (n + 1)} (hp : (p : ℕ) = i) (hn : 0 < n)
    (hlast : (ax : ℕ) + 1 = k + n) (a₀ : ι) {s : ExtSimplex l}
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ u, (R s.1 a₀ *ᵥ u) a = F.lift s.1 u r)
    (w : Fin (l + 1) → ℝ) {kk : Fin (k + (n + 1)) → ℕ} (J : ∀ a, IntSimplex (kk a) l) :
    let τ := StraightFrame.moveTime w s.1
    let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
    let prof := fun X ↦ F.profileAt τ X s.1
    ∃ dom φ G sh, ∃ T : Coord (n + 1) →L[ℝ] (Fin (k + n) → ℝ),
      IsBirthChart (l := 0) p
          (memberOverPoint (planeGraphSet F.centre F.plane (F.timedHeight ax w) J) s) dom φ G sh ∧
        (∀ Y, φ (Pi.single p Y, o) = F.axisPoint ax τ Y s.1) ∧
        (∀ Y, axisRestriction (fun x ↦ G (x, o)) p Y = prof Y) ∧
        (∀ y, F.plane s.1 y = y ↔ ∃ x, T x = y) ∧ (∀ x, T x ax = x p) ∧
        ∀ Y u u', sheetVelocity φ (Pi.single p Y, o) u =
            horizontalIncl k n (T u) + (deriv prof Y * T u ax) • lastUnit k n ∧
          fderiv ℝ (fderiv ℝ fun x ↦ G (x, o)) (Pi.single p Y) u u' =
            deriv (deriv prof) Y * (u p * u' p) +
              F.read s.1 (T u) ⬝ᵥ F.formAt τ s.1 *ᵥ F.read s.1 (T u') := by
  have hax : ∀ x, F.lift s.1 x ax = (R s.1 a₀ *ᵥ x) (Fin.last i) :=
    fun x ↦ (hR (Fin.last i) ax (by simp; omega) (by simp; omega) x).symm
  intro τ o prof
  obtain ⟨c₀, e, T, G, σ, he, hce, hTp, hsheet, hc₀, hT, hh, hax'⟩ :=
    h.exists_memberSheet hp hn hR hlast w 0
  obtain ⟨hcone, hal, -⟩ := h.straightPath_mem τ s.1
  obtain ⟨x₀, hμ⟩ := h.exists_isInflectedProfile τ s.1
  set v := straightPathAxis (F.rows s.1) (F.axis s.1) (pieceClock 1 τ)
  have heax : e ax = 1 := by
    rw [he, Pi.smul_apply, smul_eq_mul, hax, inv_mul_cancel₀ (hcone a₀).2.1.ne']
  set T' := (F.read s.1).comp T
  have hT' : ∀ x, F.lift s.1 (T' x) = T x := fun x ↦ h.lift_read _ _
  have hker : F.formAt τ s.1 *ᵥ F.read s.1 e = 0 := by
    rw [he, map_smul, h.read_lift, mulVec_smul, hal.kernel, smul_zero]
  have hrow : ∀ x, R s.1 a₀ (Fin.last i) ⬝ᵥ T' x = T x ax := fun x ↦
    (hax (T' x)).symm.trans (congrFun (hT' x) ax)
  have hcoord : ∀ x, T x ax = x p := fun x ↦ by
    conv_lhs => rw [← Generation.single_add_axisCross (p := p) (u := x), map_add,
      single_eq_smul p (x p), map_smul, hTp]
    rw [Pi.add_apply, Pi.smul_apply, heax, smul_eq_mul, mul_one]
    have := hsheet.cross_row ((0 : ℝ), o) (Generation.axisCross p x) (Generation.axisCross_self p x)
      p le_rfl (by omega) ax (by omega)
    rw [this, Generation.axisCross_self, add_zero]
  let f := fun x : Fin (n + 1) → ℝ ↦ axisQuadratic p G (x, o)
  have hf : f = fun x ↦ straightHeight prof (R s.1 a₀ (Fin.last i)) (F.formAt τ s.1) (T' x) := by
    funext x
    refine (hh x o).symm.trans ?_
    have hkv : ∀ u, F.read s.1 e ⬝ᵥ F.formAt τ s.1 *ᵥ u = 0 := fun u ↦ by
      rw [dotProduct_mulVec, ← mulVec_transpose, hal.symm, hker, zero_dotProduct]
    simp only [StraightFrame.timedHeight, straightHeight, hrow, hce, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, heax, smul_eq_mul, mul_one, sub_self, zero_add, prof]
    rw [show F.centre s.1 - F.centre s.1 ax • e + T x - F.centre s.1 =
      T x - F.centre s.1 ax • e by abel]
    simp [map_sub, mulVec_sub, mulVec_smul, hker, sub_dotProduct, hkv, T', τ]
  have hd := fun x u w' ↦
    fderiv_straightHeight_comp (r := R s.1 a₀ (Fin.last i)) hμ.contDiff hal.symm T' x u w'
  have hsingle : ∀ Y, R s.1 a₀ (Fin.last i) ⬝ᵥ T' (Pi.single p Y) = Y := fun Y ↦ by
    rw [hrow, hcoord, Pi.single_eq_same]
  have hT's : ∀ Y, F.formAt τ s.1 *ᵥ T' (Pi.single p Y) = 0 := fun Y ↦ by
    rw [single_eq_smul, map_smul, mulVec_smul, ContinuousLinearMap.comp_apply, hTp, hker,
      smul_zero]
  refine ⟨_, _, _, _, T, hsheet.isBirthChart_planeGraph hTp hc₀ hT (J := J) fun x ↦ hh x o,
    fun Y ↦ ?_, fun Y ↦ congrFun (hax' o) Y, hT, hcoord, fun Y u u' ↦ ⟨?_, ?_⟩⟩
  · funext r
    induction r using Fin.lastCases with
    | last =>
      refine (IsAxisSheet.axisSheet_last (F := G) _).trans ((congrFun (hax' o) Y).trans ?_)
      simp [StraightFrame.axisPoint, τ]
    | cast r =>
      refine (congrFun (IsAxisSheet.horizontal_axisSheet_const (F := G) hTp (Pi.single p Y) o)
        r).trans ?_
      rw [single_eq_smul p Y, map_smul, hTp, hce, he, hR (Fin.last i) ax (by simp; omega)
        (by simp; omega)]
      simp [StraightFrame.axisPoint, v]
      ring
  · funext r
    induction r using Fin.lastCases with
    | last =>
      refine (hsheet.sheetVelocity_last _ _ _).trans ?_
      rw [show (fun y ↦ axisQuadratic p G (y, o)) = _ from hf, (hd _ u 0).1, hsingle, hrow, hT's]
      simp [horizontalIncl, lastUnit, prof]
    | cast r =>
      refine (congrFun (DFunLike.congr_fun (fderiv_horizontal_axisSheet_affine (c := fun _ ↦ c₀)
        (e := fun _ ↦ e) (L := fun _ ↦ T) hsheet (Pi.single p Y, o)) u) r).trans ?_
      show (u p • e + T (Generation.axisCross p u)) r = _
      rw [← hTp, ← map_smul, ← map_add, ← single_eq_smul, Generation.single_add_axisCross]
      simp [horizontalIncl, lastUnit, Fin.castSucc_ne_last]
  · rw [show (fun x ↦ axisQuadratic p G (x, o)) = _ from hf, (hd _ _ _).2, hsingle, hrow, hrow,
      hcoord, hcoord, mul_assoc]
    rfl

/-- **The data along the axes of the members**: with a factor of the form and second derivatives
allowed over the factor the data are in the class, for every mark at a point of the axis whose
product reads the velocities over the plane by the coordinates, with the covectors and the weights
given. -/
theorem exists_chart_hasAxisDataAt {p : Fin (n + 1)} (hp : (p : ℕ) = i) (hn : 0 < n)
    (hlast : (ax : ℕ) + 1 = k + n) (a₀ : ι) {s : ExtSimplex l}
    {R₁ : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ u, (R₁ s.1 a₀ *ᵥ u) a = F.lift s.1 u r)
    (w : Fin (l + 1) → ℝ) {F₁ : StraightFrame k n i l} (h₁ : IsStraightFrame R₁ F₁) {m : ℝ}
    (hm : 0 < m) (hplane : F₁.plane s.1 = F.plane s.1) (hread : F₁.read s.1 = F.read s.1)
    (hlift : F₁.lift s.1 = F.lift s.1) :
      let τ := StraightFrame.moveTime w s.1
      F₁.formAt τ s.1 = m • F.formAt τ s.1 → ∀ {kk : Fin (k + (n + 1)) → ℕ}
      (J : ∀ a, IntSimplex (kk a) l),
      let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
      ∃ dom φ G sh,
        IsBirthChart (l := 0) p
          (memberOverPoint (planeGraphSet F₁.centre F₁.plane (F₁.timedHeight ax w) J) s)
          dom φ G sh ∧
        (∀ Y, φ (Pi.single p Y, o) = F₁.axisPoint ax τ Y s.1) ∧
        (∀ Y, axisRestriction (fun x ↦ G (x, o)) p Y = F₁.profileAt τ Y s.1) ∧
        ∀ Y (μ : Mark k n),
          (let vel := fun u ↦ horizontalIncl k n u +
            (deriv (fun X ↦ F₁.profileAt τ X s.1) Y * u ax) • lastUnit k n
          (∀ u u', F.plane s.1 u = u → F.plane s.1 u' = u' →
            weightedDot μ.2.1 (vel u) (vel u') = F.read s.1 u ⬝ᵥ F.read s.1 u') ∧
          (∀ a u, F.plane s.1 u = u → μ.1 a ⬝ᵥ vel u = ℓ s a ⬝ᵥ F.read s.1 u) ∧
          μ.2.2 = t s) →
          (∀ c ∈ uIcc 0 (deriv (deriv fun X ↦ F₁.profileAt τ X s.1) Y),
            (s, c / m) ∈ F.boundSet ax g ℓ t) →
          HasAxisDataAt p (IsPairClass g i) μ (sheetVelocity φ (Pi.single p Y, o))
            (fun x ↦ G (x, o)) Y := by
  intro τ hform kk J o
  obtain ⟨dom, φ, G, sh, T, hchart, hφ, hG, hT, hcoord, hd⟩ :=
    h₁.exists_chart_straightData hp hn hlast a₀
      (fun a r ha hr u ↦ hlift.symm ▸ hR a r ha hr u) w J
  obtain ⟨x₀, hμ⟩ := h₁.exists_isInflectedProfile τ s.1
  set prof := fun X ↦ F₁.profileAt τ X s.1
  refine ⟨dom, φ, G, sh, hchart, hφ, hG, fun Y μ hμc hY M hM c hc ↦ ?_⟩
  obtain ⟨hprod, hcov, hwt⟩ := hμc
  set T' := (F.read s.1).comp T
  have hT' : ∀ x, F.lift s.1 (T' x) = T x := fun x ↦ h.lift_read _ _
  set V := sheetVelocity φ (Pi.single p Y, o)
  have hV : ∀ x, V x = horizontalIncl k n (T x) + (deriv prof Y * T x ax) • lastUnit k n :=
    fun x ↦ (hd Y x 0).1
  let E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ := Matrix.of fun r b ↦ T' (M b) r
  have hEu : ∀ u, E *ᵥ u = T' (frameMap M u) := fun u ↦ by
    rw [frameMap_apply, map_sum]
    funext r
    simp [E, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hPT : ∀ x, F.plane s.1 (T x) = T x := fun x ↦ hplane ▸ (hT _).2 ⟨x, rfl⟩
  have hE : Eᵀ * E = 1 := by
    ext a b
    have := hM.weightedDot_eq a b
    rw [coordVector_velocityFrame, coordVector_velocityFrame, hV, hV,
      hprod _ _ (hPT _) (hPT _)] at this
    simpa [E, Matrix.mul_apply, Matrix.one_apply, dotProduct, T'] using this
  have hEP : ∀ b, F.plane s.1 (F.lift s.1 (Eᵀ b)) = F.lift s.1 (Eᵀ b) := fun b ↦ by
    rw [show Eᵀ b = T' (M b) from rfl, hT']
    exact hPT _
  have hEax : ∀ u, F.lift s.1 (E *ᵥ u) ax = frameMap M u p := fun u ↦ by
    rw [hEu, hT', hcoord]
  have hG' : axisRestriction (fun x ↦ G (x, o)) p = prof := funext hG
  rw [hG'] at hc
  refine StraightFrame.isPairClass_of_mem_boundSet (τ := τ) (hY c hc) hm (hμ.third Y) hE hEP
    (fun u u' ↦ ?_) (fun u ↦ ?_) ?_
  · show (axisJet _ p Y _ M _ c).1 u u' = _
    rw [axisJet_hessian, hG', hEax, hEax, (hd _ _ _).2, hEu, hEu, hread, hform, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    simp only [T', ContinuousLinearMap.comp_apply]
    ring
  · show (axisJet _ p Y _ M _ c).2.1 u u u = _
    rw [axisJet_cubic, hG', hEax]
  · refine Prod.ext (funext fun a ↦ funext fun b ↦ ?_) (funext fun b ↦ funext fun r ↦ ?_)
    · show μ.1 a ⬝ᵥ coordVector (velocityFrame V M b) = ℓ s a ⬝ᵥ Eᵀ b
      rw [coordVector_velocityFrame, hV, hcov a _ (hPT _)]
      rfl
    · show Real.exp (μ.2.2 r.castSucc / 2) * coordVector (velocityFrame V M b) r.castSucc =
        Real.exp (t s r.castSucc / 2) * F.lift s.1 (T' (M b)) r
      rw [coordVector_velocityFrame, hV, hwt, hT']
      simp [horizontalIncl, lastUnit, Fin.castSucc_ne_last]

end IsStraightFrame

end TangleGeneral.Higher
