import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Slope
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Smooth

/-!
# The Hessians of an aligned birth class

At a birth of an aligned class the negative directions and the kernel span the rows of a matrix
`B`, an axis `v` in the span spans the kernel, and the Hessian is positive on the orthogonal
complement of the span.  For fixed rows and axis these forms are convex, as are those allowed by
a slope.  An allowed one makes the pairing of the slope positive on the span; where it is so for
finitely many slopes, the model of the Morse class with its negative square along the axis given
back is aligned and allowed for all of them, for every axis in the span and every small scale.  So
the straight segment to this model stays in all classes.

## Main definitions

* `TangleGeneral.Higher.birthModelForm ε B v`: the model.
* `TangleGeneral.Higher.IsAlignedBirthForm B v H`: the aligned forms.

## Main results

* `TangleGeneral.Higher.convex_setOf_isAlignedBirthForm`
* `TangleGeneral.Higher.IsAlignedBirthForm.pairsPositively`: the condition on the span.
* `TangleGeneral.Higher.isAlignedBirthForm_birthModelForm`, `isSlopeForm_birthModelForm`
* `TangleGeneral.Higher.IsAlignedBirthForm.lineMap`: the segment to the model.
* `TangleGeneral.Higher.contDiffAt_birthModelForm`: the model varies smoothly.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ}

/-- The model of a birth: that of the Morse class plus its negative square along the axis. -/
def birthModelForm (ε : ℝ) (B : Matrix (Fin j) (Fin d) ℝ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  slopeModel ε B + (ε / (B *ᵥ v ⬝ᵥ B *ᵥ v)) •
    vecMulVec (Bᵀ *ᵥ (B *ᵥ v)) (Bᵀ *ᵥ (B *ᵥ v))

/-- The forms of an aligned birth: they kill the axis, are negative on the span of the rows of
`B` across it and positive on the orthogonal complement of the span, which they separate. -/
structure IsAlignedBirthForm (B : Matrix (Fin j) (Fin d) ℝ) (v : Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- The form is symmetric. -/
  symm : Hᵀ = H
  /-- It kills the axis. -/
  kernel : H *ᵥ v = 0
  /-- It separates the span from its complement. -/
  orth : ∀ c w, B *ᵥ w = 0 → (Bᵀ *ᵥ c) ⬝ᵥ H *ᵥ w = 0
  /-- It is negative on the span across the axis. -/
  neg : ∀ c, Bᵀ *ᵥ c ≠ 0 → (Bᵀ *ᵥ c) ⬝ᵥ v = 0 → (Bᵀ *ᵥ c) ⬝ᵥ H *ᵥ (Bᵀ *ᵥ c) < 0
  /-- It is positive on the complement. -/
  pos : ∀ w, B *ᵥ w = 0 → w ≠ 0 → 0 < w ⬝ᵥ H *ᵥ w

/-- **The forms of an aligned birth are convex.** -/
theorem convex_setOf_isAlignedBirthForm (B : Matrix (Fin j) (Fin d) ℝ) (v : Fin d → ℝ) :
    Convex ℝ {H | IsAlignedBirthForm B v H} := by
  intro H hH K hK a b ha hb hab
  have hv : ∀ u w, u ⬝ᵥ (a • H + b • K) *ᵥ w = a * (u ⬝ᵥ H *ᵥ w) + b * (u ⬝ᵥ K *ᵥ w) := fun u w ↦ by
    simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  have comb : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + b * y := fun {x y} hx hy ↦
    (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  refine ⟨by simp [hH.symm, hK.symm],
    by simp [add_mulVec, smul_mulVec, hH.kernel, hK.kernel],
    fun c w hw ↦ by simp [hv, hH.orth c w hw, hK.orth c w hw],
    fun c hc hc' ↦ ?_, fun w hw hw' ↦ ?_⟩
  · rw [hv]
    have := comb (neg_pos.2 (hH.neg c hc hc')) (neg_pos.2 (hK.neg c hc hc'))
    linarith
  · rw [hv]
    exact comb (hH.pos w hw hw') (hK.pos w hw hw')

variable {B : Matrix (Fin j) (Fin d) ℝ} {v : Fin d → ℝ}

/-- The projection fixes the span. -/
theorem rowProjection_mulVec_transpose (hB : IsUnit (B * Bᵀ).det) (c : Fin j → ℝ) :
    rowProjection B *ᵥ (Bᵀ *ᵥ c) = Bᵀ *ᵥ c := by
  rw [rowProjection, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hB,
    Matrix.mul_one]

/-- A vector of the span which the rows kill is zero. -/
theorem eq_zero_of_mulVec_eq_zero {w : Fin d → ℝ} (hw : rowProjection B *ᵥ w = w)
    (h : B *ᵥ w = 0) : w = 0 := by
  rw [← hw, rowProjection, ← mulVec_mulVec, h, mulVec_zero]

/-- The square along the axis is positive. -/
theorem axis_sq_pos (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0) : 0 < B *ᵥ v ⬝ᵥ B *ᵥ v :=
  (Finset.sum_nonneg fun a _ ↦ mul_self_nonneg ((B *ᵥ v) a)).lt_of_ne
    (Ne.symm (mt dotProduct_self_eq_zero.1 fun h ↦ hv0 (eq_zero_of_mulVec_eq_zero hv h)))

/-- The values of the model: those of the Morse model with the square along the axis. -/
theorem dotProduct_birthModelForm (ε : ℝ) (B : Matrix (Fin j) (Fin d) ℝ) (v u w : Fin d → ℝ) :
    u ⬝ᵥ birthModelForm ε B v *ᵥ w = u ⬝ᵥ slopeModel ε B *ᵥ w +
      ε / (B *ᵥ v ⬝ᵥ B *ᵥ v) * (B *ᵥ v ⬝ᵥ B *ᵥ w) * (B *ᵥ v ⬝ᵥ B *ᵥ u) := by
  have hb : ∀ x, Bᵀ *ᵥ (B *ᵥ v) ⬝ᵥ x = B *ᵥ v ⬝ᵥ B *ᵥ x := fun x ↦ by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  rw [birthModelForm, add_mulVec, smul_mulVec, vecMulVec_mulVec, hb, op_smul_eq_smul, smul_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm u (Bᵀ *ᵥ _), hb]

/-- **The model is an aligned form.** -/
theorem isAlignedBirthForm_birthModelForm {ε : ℝ} (hε : 0 < ε) (hB : IsUnit (B * Bᵀ).det)
    (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0) :
    IsAlignedBirthForm B v (birthModelForm ε B v) := by
  have hq := axis_sq_pos hv hv0
  set q := B *ᵥ v ⬝ᵥ B *ᵥ v with hqdef
  have hM : ∀ w, slopeModel ε B *ᵥ w = w - rowProjection B *ᵥ w - ε • Bᵀ *ᵥ (B *ᵥ w) := fun w ↦ by
    simp [slopeModel, sub_mulVec, smul_mulVec, mulVec_mulVec]
  have hker : ∀ w, B *ᵥ w = 0 → slopeModel ε B *ᵥ w = w := fun w hw ↦ by
    rw [hM, rowProjection, ← mulVec_mulVec, hw, mulVec_zero, mulVec_zero, smul_zero, sub_zero,
      sub_zero]
  refine ⟨?_, ?_, fun c w hw ↦ ?_, fun c hc hcv ↦ ?_, fun w hw hw' ↦ ?_⟩
  · simp [birthModelForm, slopeModel, transpose_rowProjection, transpose_mul,
      transpose_vecMulVec]
  · have hb : Bᵀ *ᵥ (B *ᵥ v) ⬝ᵥ v = q := by rw [mulVec_transpose, ← dotProduct_mulVec]
    rw [birthModelForm, add_mulVec, smul_mulVec, vecMulVec_mulVec, hb, op_smul_eq_smul, smul_smul,
      hM, hv, sub_self, zero_sub, ← hqdef, div_mul_cancel₀ _ hq.ne', neg_add_cancel]
  · rw [dotProduct_birthModelForm, hker w hw, hw, dotProduct_zero, mul_zero, zero_mul, add_zero,
      mulVec_transpose, ← dotProduct_mulVec, hw, dotProduct_zero]
  · set u := Bᵀ *ᵥ c
    have hu : rowProjection B *ᵥ u = u := rowProjection_mulVec_transpose hB c
    set e := B *ᵥ v ⬝ᵥ B *ᵥ u with he
    set r := B *ᵥ u - (e / q) • B *ᵥ v with hr
    have hr0 : r ≠ 0 := fun h0 ↦ by
      have hz : u - (e / q) • v = 0 := eq_zero_of_mulVec_eq_zero
        (by rw [mulVec_sub, mulVec_smul, hu, hv]) (by rw [mulVec_sub, mulVec_smul, ← hr, h0])
      have hv' := congrArg (· ⬝ᵥ v) hz
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul, hcv, zero_dotProduct] at hv'
      have hl : e / q = 0 :=
        (mul_eq_zero.1 (show e / q * (v ⬝ᵥ v) = 0 by linarith)).resolve_right
          (dotProduct_self_pos hv0).ne'
      rw [hl, zero_smul, sub_zero] at hz
      exact hc hz
    have hrr : r ⬝ᵥ r = B *ᵥ u ⬝ᵥ B *ᵥ u - e / q * e := by
      simp only [hr, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (B *ᵥ u) (B *ᵥ v), ← he, ← hqdef]
      field_simp
      ring
    have hpos : 0 < r ⬝ᵥ r :=
      (Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (r a)).lt_of_ne
        (Ne.symm (mt dotProduct_self_eq_zero.1 hr0))
    rw [dotProduct_birthModelForm, dotProduct_slopeModel hB, hu, sub_self, zero_dotProduct,
      zero_sub, ← he, ← hqdef, show -(ε * (B *ᵥ u ⬝ᵥ B *ᵥ u)) + ε / q * e * e = -(ε * (r ⬝ᵥ r)) by
        rw [hrr]; ring, neg_lt_zero]
    exact mul_pos hε hpos
  · rw [dotProduct_birthModelForm, hker w hw, hw, dotProduct_zero, mul_zero, add_zero]
    exact dotProduct_self_pos hw'

/-- **The model is allowed by every slope.** -/
theorem isSlopeForm_birthModelForm {ι : Type*} [Fintype ι] {R : ι → Matrix (Fin j) (Fin d) ℝ}
    {ε : ℝ} (h : ∀ i, PairsPositively (R i) B) (i : ι) (hε : 0 < ε) (hε' : ε ≤ slopeScale R B)
    (v : Fin d → ℝ) : IsSlopeForm (R i) B (birthModelForm ε B v) := fun u hu hle ↦ by
  refine isSlopeForm_slopeModel h i hε hε' u hu ((le_add_of_nonneg_right ?_).trans
    ((dotProduct_birthModelForm ε B v u u).ge.trans hle))
  rw [mul_assoc]
  exact mul_nonneg (div_nonneg hε.le (Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _))
    (mul_self_nonneg _)

namespace IsAlignedBirthForm

variable {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsAlignedBirthForm B v H)
include hH

/-- An aligned form is not positive on the span. -/
theorem nonpos (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0) {u : Fin d → ℝ}
    (hu : rowProjection B *ᵥ u = u) : u ⬝ᵥ H *ᵥ u ≤ 0 := by
  set a := (u ⬝ᵥ v) / (v ⬝ᵥ v)
  set m := u - a • v with hm
  have hfix : Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ m)) = m := by
    rw [mulVec_mulVec, mulVec_mulVec, ← rowProjection, hm, mulVec_sub, mulVec_smul, hu, hv]
  have hmv : m ⬝ᵥ v = 0 := by
    rw [hm, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      div_mul_cancel₀ _ (dotProduct_self_pos hv0).ne', sub_self]
  have hkv : ∀ x, v ⬝ᵥ H *ᵥ x = 0 := fun x ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH.symm, hH.kernel, zero_dotProduct]
  have hle : m ⬝ᵥ H *ᵥ m ≤ 0 := by
    rcases eq_or_ne m 0 with h0 | h0
    · simp [h0]
    · have := hH.neg ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ m)) (by rwa [hfix]) (by rwa [hfix])
      rw [hfix] at this
      exact this.le
  rwa [show u = m + a • v by rw [hm, sub_add_cancel], mulVec_add, mulVec_smul, hH.kernel,
    smul_zero, add_zero, add_dotProduct, smul_dotProduct, hkv, smul_zero, add_zero]

/-- **An allowed aligned form makes the pairing positive on the span** of independent rows. -/
theorem pairsPositively (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0) (hB : IsUnit (B * Bᵀ).det)
    {R : Matrix (Fin j) (Fin d) ℝ} (h : IsSlopeForm R B H) : PairsPositively R B := fun c hc ↦ by
  have hne : Bᵀ *ᵥ c ≠ 0 := fun h0 ↦ hc (mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 hB) (by rw [← mulVec_mulVec, h0, mulVec_zero, mulVec_zero]))
  simpa only [mulVec_mulVec] using
    h _ hne (hH.nonpos hv hv0 (rowProjection_mulVec_transpose hB c))

/-- **The segment to the model stays in every class.** -/
theorem lineMap {ι : Type*} [Fintype ι] {R : ι → Matrix (Fin j) (Fin d) ℝ} {ε : ℝ}
    (hS : ∀ i, IsSlopeForm (R i) B H) (h : ∀ i, PairsPositively (R i) B) (hε : 0 < ε)
    (hε' : ε ≤ slopeScale R B) (hB : IsUnit (B * Bᵀ).det) (hv : rowProjection B *ᵥ v = v)
    (hv0 : v ≠ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsAlignedBirthForm B v ((1 - t) • H + t • birthModelForm ε B v) ∧
      ∀ i, IsSlopeForm (R i) B ((1 - t) • H + t • birthModelForm ε B v) :=
  ⟨convex_setOf_isAlignedBirthForm B v hH (isAlignedBirthForm_birthModelForm hε hB hv hv0)
      (sub_nonneg.2 ht.2) ht.1 (by ring),
    fun i ↦ convex_setOf_isSlopeForm _ _ (hS i) (isSlopeForm_birthModelForm h i hε hε' v)
      (sub_nonneg.2 ht.2) ht.1 (by ring)⟩

end IsAlignedBirthForm

/-- **The entries of the model are smooth** in the rows and the axis. -/
theorem contDiffAt_birthModelForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {r : WithTop ℕ∞} {x : P} {ε : P → ℝ} {B : P → Matrix (Fin j) (Fin d) ℝ} {v : P → Fin d → ℝ}
    (hε : ContDiffAt ℝ r ε x) (hB : ∀ a b, ContDiffAt ℝ r (fun y ↦ B y a b) x)
    (hv : ∀ b, ContDiffAt ℝ r (fun y ↦ v y b) x) (h : IsUnit (B x * (B x)ᵀ).det)
    (hfix : rowProjection (B x) *ᵥ v x = v x) (hv0 : v x ≠ 0) (a b : Fin d) :
    ContDiffAt ℝ r (fun y ↦ birthModelForm (ε y) (B y) (v y) a b) x := by
  have hBv : ∀ c, ContDiffAt ℝ r (fun y ↦ (B y *ᵥ v y) c) x := fun c ↦ by
    simp only [mulVec, dotProduct]
    exact ContDiffAt.sum fun e _ ↦ (hB c e).mul (hv e)
  have hb : ∀ e, ContDiffAt ℝ r (fun y ↦ ((B y)ᵀ *ᵥ (B y *ᵥ v y)) e) x := fun e ↦ by
    simp only [mulVec_transpose, vecMul, dotProduct]
    exact ContDiffAt.sum fun c _ ↦ (hBv c).mul (hB c e)
  simp only [birthModelForm, slopeModel, rowProjection, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  refine ((contDiffAt_const.sub ?_).sub (hε.mul (contDiffAt_mul_apply (fun a b ↦ hB b a) hB a b)))
    |>.add ((hε.div ?_ (axis_sq_pos hfix hv0).ne').mul ((hb a).mul (hb b)))
  · exact contDiffAt_mul_apply (contDiffAt_mul_apply (fun a b ↦ hB b a)
      (contDiffAt_inv_apply (contDiffAt_mul_apply hB fun a b ↦ hB b a) h)) hB a b
  · simp only [dotProduct]
    exact ContDiffAt.sum fun c _ ↦ (hBv c).mul (hBv c)

end TangleGeneral.Higher
