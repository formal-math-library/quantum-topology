import Canon.TangleGeneral.Higher.Proofs.Birth.LabelStraight
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Data
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.MatchedForms

/-!
# The forms of a meet over a dual framing

In coordinates of a plane let a product and vectors be given with which finitely many slopes pair
positively.  The symmetric forms which separate the span of the vectors from its orthogonal, are
negative on it and are allowed by all the slopes form a convex set, with a member that depends
continuously on product and vectors.  Products and such vectors form convex sets, so any two Morse
data of a meet over one plane are joined by three straight segments.

## Main definitions

* `TangleGeneral.Higher.productRows G V`: the coordinates along the vectors, orthogonally.
* `TangleGeneral.Higher.IsMeetForm R G V H`: the forms.
* `TangleGeneral.Higher.meetFormModel R G V`: the model.

## Main results

* `TangleGeneral.Higher.convex_setOf_isMeetForm`, `isMeetForm_meetFormModel`.
* `TangleGeneral.Higher.continuous_meetFormModel`: continuity.
* `TangleGeneral.Higher.IsMeetForm.isMatchedForm`: they give data.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ}

/-- The coordinates along the vectors of the orthogonal projection to their span. -/
def productRows (G : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin j) ℝ) :
    Matrix (Fin j) (Fin d) ℝ :=
  (Vᵀ * G * V)⁻¹ * Vᵀ * G

/-- The form of a positive definite matrix bounds the square of a product by that of the inverse
matrix. -/
theorem sq_dotProduct_le_inv {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (r z : Fin d → ℝ) :
    (r ⬝ᵥ z) ^ 2 ≤ (r ⬝ᵥ G⁻¹ *ᵥ r) * (z ⬝ᵥ G *ᵥ z) := by
  have hu : IsUnit G.det := (isUnit_iff_isUnit_det _).1 hG.isUnit
  have hT : Gᵀ = G := (conjTranspose_eq_transpose_of_trivial G).symm.trans hG.isHermitian
  set x := G⁻¹ *ᵥ r with hx
  have hGx : G *ᵥ x = r := by rw [hx, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hnonneg : ∀ v, 0 ≤ v ⬝ᵥ G *ᵥ v := fun v ↦ by
    simpa using hG.posSemidef.dotProduct_mulVec_nonneg v
  have hxz : x ⬝ᵥ G *ᵥ z = r ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, hGx]
  rcases eq_or_ne x 0 with h0 | h0
  · have hr : r = 0 := by rw [← hGx, h0, mulVec_zero]
    simp [hr]
  have hpos : 0 < x ⬝ᵥ G *ᵥ x := by simpa using hG.dotProduct_mulVec_pos h0
  have h := hnonneg (z - ((r ⬝ᵥ z) / (x ⬝ᵥ G *ᵥ x)) • x)
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, hxz, hGx, dotProduct_comm z r, dotProduct_comm x r] at h
  rw [hGx, dotProduct_comm x r] at hpos
  field_simp at h
  rw [hx] at h hpos ⊢
  nlinarith

section Convex

variable {ι : Type*} {R : ι → Matrix (Fin j) (Fin d) ℝ} {G H : Matrix (Fin d) (Fin d) ℝ}
  {V : Matrix (Fin d) (Fin j) ℝ}

/-- **The forms of a meet** over a product and vectors: negative on the span of the vectors,
separating it from its orthogonal, and allowed by every slope. -/
structure IsMeetForm (R : ι → Matrix (Fin j) (Fin d) ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin j) ℝ) (H : Matrix (Fin d) (Fin d) ℝ) : Prop where
  /-- The form is symmetric. -/
  symm : Hᵀ = H
  /-- It separates the span from its orthogonal. -/
  orth : ∀ c z, productRows G V *ᵥ z = 0 → z ⬝ᵥ H *ᵥ (V *ᵥ c) = 0
  /-- It is negative on the span. -/
  neg : ∀ c, c ≠ 0 → (V *ᵥ c) ⬝ᵥ H *ᵥ (V *ᵥ c) < 0
  /-- Every slope allows it. -/
  slope : ∀ i, IsSlopeForm (R i) (productRows G V) H

/-- **For a fixed product and vectors the forms are convex.** -/
theorem convex_setOf_isMeetForm (R : ι → Matrix (Fin j) (Fin d) ℝ)
    (G : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) (Fin j) ℝ) :
    Convex ℝ {H | IsMeetForm R G V H} := by
  intro H hH K hK a b ha hb hab
  have hv : ∀ u w, u ⬝ᵥ (a • H + b • K) *ᵥ w = a * (u ⬝ᵥ H *ᵥ w) + b * (u ⬝ᵥ K *ᵥ w) := fun u w ↦ by
    simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  refine ⟨by simp [hH.symm, hK.symm], fun c z hz ↦ by
    rw [hv, hH.orth c z hz, hK.orth c z hz, mul_zero, mul_zero, add_zero],
    fun c hc ↦ ?_, fun i ↦ convex_setOf_isSlopeForm _ _ (hH.slope i) (hK.slope i) ha hb hab⟩
  rw [hv]
  have h := (convex_Iio (0 : ℝ)) (hH.neg c hc) (hK.neg c hc) ha hb hab
  exact h

/-- Vectors on which a slope pairs positively are independent. -/
theorem mulVec_ne_zero_of_pairing {R : Matrix (Fin j) (Fin d) ℝ}
    (h : ∀ c, c ≠ 0 → 0 < (R * V) *ᵥ c ⬝ᵥ c) {c : Fin j → ℝ} (hc : c ≠ 0) : V *ᵥ c ≠ 0 := fun e ↦ by
  have := h c hc
  rw [← mulVec_mulVec, e, mulVec_zero, zero_dotProduct] at this
  exact lt_irrefl _ this

/-- The Gram matrix of independent vectors is invertible. -/
theorem isUnit_det_transpose_mul_mul (hG : G.PosDef) (hV : ∀ c, c ≠ 0 → V *ᵥ c ≠ 0) :
    IsUnit (Vᵀ * G * V).det := by
  refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun c c' he ↦ ?_)
  by_contra hne
  have h : 0 < (V *ᵥ (c - c')) ⬝ᵥ G *ᵥ (V *ᵥ (c - c')) := by
    simpa using hG.dotProduct_mulVec_pos (hV _ (sub_ne_zero.2 hne))
  have e : ∀ x, (V *ᵥ x) ⬝ᵥ G *ᵥ (V *ᵥ x) = x ⬝ᵥ (Vᵀ * G * V) *ᵥ x := fun x ↦ by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Vᵀ,
      vecMul_transpose]
  rw [e, mulVec_sub, he, sub_self, dotProduct_zero] at h
  exact lt_irrefl _ h

/-- The coordinates of the vectors are the unit ones. -/
theorem productRows_mul (hu : IsUnit (Vᵀ * G * V).det) : productRows G V * V = 1 := by
  rw [productRows, Matrix.mul_assoc ((Vᵀ * G * V)⁻¹ * Vᵀ), Matrix.mul_assoc (Vᵀ * G * V)⁻¹,
    ← Matrix.mul_assoc Vᵀ, nonsing_inv_mul _ hu]

/-- Vectors with zero coordinates are orthogonal to the span. -/
theorem mulVec_eq_zero_of_productRows (hu : IsUnit (Vᵀ * G * V).det) {u : Fin d → ℝ}
    (h : productRows G V *ᵥ u = 0) : (Vᵀ * G) *ᵥ u = 0 := by
  have e := congrArg ((Vᵀ * G * V) *ᵥ ·) h
  simp only [productRows, mulVec_mulVec, mulVec_zero, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hu, Matrix.one_mul] at e
  exact e

/-- The orthogonal part of a vector. -/
theorem productRows_sub (hu : IsUnit (Vᵀ * G * V).det) (u : Fin d → ℝ) :
    productRows G V *ᵥ (u - V *ᵥ (productRows G V *ᵥ u)) = 0 := by
  rw [mulVec_sub, mulVec_mulVec _ (productRows G V) V, productRows_mul hu, one_mulVec, sub_self]

namespace IsMeetForm

variable (h : IsMeetForm R G V H)
include h

/-- Forms of a meet are matched with the coordinates of the span. -/
theorem isMatchedForm (i : ι) : IsMatchedForm (R i) (productRows G V) H :=
  ⟨h.symm, h.slope i, ⟨V, h.neg⟩⟩

end IsMeetForm

end Convex

section Model

variable {ι : Type*} [Fintype ι] {R : ι → Matrix (Fin j) (Fin d) ℝ}
  {G : Matrix (Fin d) (Fin d) ℝ} {V : Matrix (Fin d) (Fin j) ℝ}

/-- The pairing of a slope with vectors as a symmetric matrix. -/
def dualPairing (R : Matrix (Fin j) (Fin d) ℝ) (V : Matrix (Fin d) (Fin j) ℝ) :
    Matrix (Fin j) (Fin j) ℝ :=
  R * V + (R * V)ᵀ

/-- The bound of the slope off the span. -/
def dualBound (R : Matrix (Fin j) (Fin d) ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin j) ℝ) : ℝ :=
  4 * (dualPairing R V)⁻¹.trace ^ 2 * (R * G⁻¹ * Rᵀ).trace

/-- The factor of the model. -/
def meetFactor (R : ι → Matrix (Fin j) (Fin d) ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin j) ℝ) : ℝ :=
  (1 + ∑ i, dualBound (R i) G V)⁻¹

/-- **The model of a meet**: the product off the span less the factor times the squares of the
coordinates along it. -/
def meetFormModel (R : ι → Matrix (Fin j) (Fin d) ℝ) (G : Matrix (Fin d) (Fin d) ℝ)
    (V : Matrix (Fin d) (Fin j) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  G - G * V * productRows G V - meetFactor R G V • ((productRows G V)ᵀ * productRows G V)

/-- The trace of the slope in the inverse product bounds its squares. -/
theorem mulVec_self_le_trace (hG : G.PosDef) (R : Matrix (Fin j) (Fin d) ℝ) (z : Fin d → ℝ) :
    R *ᵥ z ⬝ᵥ R *ᵥ z ≤ (R * G⁻¹ * Rᵀ).trace * (z ⬝ᵥ G *ᵥ z) := by
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h := sq_dotProduct_le_inv hG (R a) z
  have e : R a ⬝ᵥ G⁻¹ *ᵥ R a = (R * G⁻¹ * Rᵀ).diag a := by
    rw [Matrix.mul_assoc]
    simp [dotProduct, mulVec, Matrix.mul_apply]
  rw [e] at h
  simpa [mulVec, sq] using h

/-- The bound is not negative. -/
theorem dualBound_nonneg (hG : G.PosDef) (R : Matrix (Fin j) (Fin d) ℝ) : 0 ≤ dualBound R G V := by
  refine mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.sum_nonneg fun a _ ↦ ?_)
  have h := hG.inv.posSemidef.dotProduct_mulVec_nonneg (R a)
  have e : R a ⬝ᵥ G⁻¹ *ᵥ R a = (R * G⁻¹ * Rᵀ).diag a := by
    rw [Matrix.mul_assoc]
    simp [dotProduct, mulVec, Matrix.mul_apply]
  rw [← e]
  simpa using h

/-- The factor is positive. -/
theorem meetFactor_pos (hG : G.PosDef) : 0 < meetFactor R G V :=
  inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ dualBound_nonneg hG _))

/-- The values of the model. -/
theorem dotProduct_meetFormModel (hG : G.PosDef) (hu : IsUnit (Vᵀ * G * V).det) (u w : Fin d → ℝ) :
    u ⬝ᵥ meetFormModel R G V *ᵥ w =
      (u - V *ᵥ (productRows G V *ᵥ u)) ⬝ᵥ G *ᵥ (w - V *ᵥ (productRows G V *ᵥ w)) -
        meetFactor R G V * (productRows G V *ᵥ u ⬝ᵥ productRows G V *ᵥ w) := by
  have hT : Gᵀ = G := (conjTranspose_eq_transpose_of_trivial G).symm.trans hG.isHermitian
  have h0 : (V *ᵥ (productRows G V *ᵥ u)) ⬝ᵥ G *ᵥ (w - V *ᵥ (productRows G V *ᵥ w)) = 0 := by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_eq_zero_of_productRows hu (productRows_sub hu w), dotProduct_zero]
  have hsq : u ⬝ᵥ (productRows G V)ᵀ *ᵥ (productRows G V *ᵥ w) =
      productRows G V *ᵥ u ⬝ᵥ productRows G V *ᵥ w := by
    rw [dotProduct_mulVec, vecMul_transpose]
  simp only [meetFormModel, sub_mulVec, smul_mulVec, ← mulVec_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_dotProduct, hsq] at h0 ⊢
  rw [mulVec_sub, dotProduct_sub, dotProduct_sub] at *
  linarith

/-- **The model is a form of the meet.** -/
theorem isMeetForm_meetFormModel (hG : G.PosDef)
    (hp : ∀ i c, c ≠ 0 → 0 < (R i * V) *ᵥ c ⬝ᵥ c) (hV : ∀ c, c ≠ 0 → V *ᵥ c ≠ 0) :
    IsMeetForm R G V (meetFormModel R G V) := by
  have hu := isUnit_det_transpose_mul_mul hG hV
  have hT : Gᵀ = G := (conjTranspose_eq_transpose_of_trivial G).symm.trans hG.isHermitian
  have hv := dotProduct_meetFormModel (R := R) hG hu
  have hβV : ∀ c, productRows G V *ᵥ (V *ᵥ c) = c := fun c ↦ by
    rw [mulVec_mulVec, productRows_mul hu, one_mulVec]
  refine ⟨?_, fun c z hz ↦ ?_, fun c hc ↦ ?_, fun i u hu0 hle ↦ ?_⟩
  · have e : ∀ a b, (meetFormModel R G V) a b = (meetFormModel R G V) b a := fun a b ↦ by
      have hab : ∀ a b, meetFormModel R G V a b =
          Pi.single a 1 ⬝ᵥ meetFormModel R G V *ᵥ Pi.single b 1 := fun a b ↦ by
        rw [single_dotProduct, one_mul, mulVec_single_one]; rfl
      rw [hab, hab b a, hv, hv, dotProduct_comm (productRows G V *ᵥ Pi.single a 1)]
      congr 1
      rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
    exact Matrix.ext fun a b ↦ e b a
  · rw [hv, hβV, hz, mulVec_zero, sub_self, mulVec_zero]
    simp
  · rw [hv, hβV, sub_self, mulVec_zero, zero_dotProduct, zero_sub, neg_lt_zero]
    exact mul_pos (meetFactor_pos hG) (dotProduct_self_pos (d := j) hc)
  rw [hv] at hle
  set c := productRows G V *ᵥ u with hc
  set z := u - V *ᵥ c with hz
  have huc : R i *ᵥ u = (R i * V) *ᵥ c + R i *ᵥ z := by
    rw [hz, mulVec_sub, ← mulVec_mulVec, add_sub_cancel]
  have hzz : 0 ≤ z ⬝ᵥ G *ᵥ z := by simpa using hG.posSemidef.dotProduct_mulVec_nonneg z
  rcases eq_or_ne c 0 with hc0 | hc0
  · exfalso
    have hz0 : z ≠ 0 := fun e ↦ hu0 (by rw [hz, hc0, mulVec_zero, sub_zero] at e; exact e)
    have : 0 < z ⬝ᵥ G *ᵥ z := by simpa using hG.dotProduct_mulVec_pos hz0
    rw [hc0, zero_dotProduct, mul_zero, sub_zero] at hle
    linarith
  have hsymm : ∀ x, x ⬝ᵥ dualPairing (R i) V *ᵥ x = 2 * ((R i * V) *ᵥ x ⬝ᵥ x) := fun x ↦ by
    have e : x ⬝ᵥ (R i * V)ᵀ *ᵥ x = (R i * V) *ᵥ x ⬝ᵥ x := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]
    rw [dualPairing, add_mulVec, dotProduct_add, e, dotProduct_comm x, two_mul]
  have hτ := dotProduct_self_le_trace_inv (S := dualPairing (R i) V)
    (by simp [dualPairing, add_comm]) (fun x hx ↦ by
      rw [hsymm]; exact mul_pos two_pos (hp i x hx)) c
  rw [hsymm] at hτ
  set T := (dualPairing (R i) V)⁻¹.trace
  have hcc : 0 < c ⬝ᵥ c := dotProduct_self_pos (d := j) hc0
  have hM : 0 < (R i * V) *ᵥ c ⬝ᵥ c := hp i c hc0
  have hr := mulVec_self_le_trace hG (R i) z
  set F := (R i * G⁻¹ * (R i)ᵀ).trace
  have hcs : (R i *ᵥ z ⬝ᵥ c) ^ 2 ≤ (R i *ᵥ z ⬝ᵥ R i *ᵥ z) * (c ⬝ᵥ c) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R i *ᵥ z) c
  have hε := meetFactor_pos (R := R) (V := V) hG
  have hb : meetFactor R G V * dualBound (R i) G V < 1 := by
    have hsum : dualBound (R i) G V ≤ ∑ l, dualBound (R l) G V :=
      Finset.single_le_sum (fun l _ ↦ dualBound_nonneg hG _) (Finset.mem_univ i)
    rw [meetFactor, inv_mul_lt_iff₀ (add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun _ _ ↦ dualBound_nonneg hG _)), mul_one]
    linarith
  change meetFactor R G V * (4 * T ^ 2 * F) < 1 at hb
  show 0 < R i *ᵥ u ⬝ᵥ c
  rw [huc, add_dotProduct]
  by_contra hneg
  have hT0 : 0 < T := by nlinarith
  have h₁ : c ⬝ᵥ c ≤ 2 * T * -(R i *ᵥ z ⬝ᵥ c) := by nlinarith
  have h₂ : (c ⬝ᵥ c) * (c ⬝ᵥ c) ≤ (2 * T * -(R i *ᵥ z ⬝ᵥ c)) ^ 2 := by
    rw [← sq]; exact pow_le_pow_left₀ hcc.le h₁ 2
  have hF : 0 ≤ F := by
    have := dualBound_nonneg (V := V) hG (R i)
    have h4 : 0 < 4 * T ^ 2 := by positivity
    exact nonneg_of_mul_nonneg_right (by exact this) h4
  have h₃ : R i *ᵥ z ⬝ᵥ R i *ᵥ z ≤ F * (meetFactor R G V * (c ⬝ᵥ c)) :=
    hr.trans (mul_le_mul_of_nonneg_left (by linarith) hF)
  have h₄ : (c ⬝ᵥ c) * (c ⬝ᵥ c) ≤ meetFactor R G V * (4 * T ^ 2 * F) * ((c ⬝ᵥ c) * (c ⬝ᵥ c)) := by
    refine h₂.trans ?_
    have := mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_right h₃ hcc.le)) (by positivity : (0:ℝ) ≤ 4 * T ^ 2)
    linarith
  nlinarith [mul_pos hcc hcc]

/-- **The model is continuous** in slopes, product and vectors. -/
theorem continuous_meetFormModel {X : Type*} [TopologicalSpace X]
    {R : X → ι → Matrix (Fin j) (Fin d) ℝ} {G : X → Matrix (Fin d) (Fin d) ℝ}
    {V : X → Matrix (Fin d) (Fin j) ℝ} (hR : Continuous R) (hGc : Continuous G)
    (hVc : Continuous V) (hG : ∀ x, (G x).PosDef)
    (hp : ∀ x i c, c ≠ 0 → 0 < (R x i * V x) *ᵥ c ⬝ᵥ c) (hV : ∀ x c, c ≠ 0 → V x *ᵥ c ≠ 0) :
    Continuous fun x ↦ meetFormModel (R x) (G x) (V x) := by
  have inv : ∀ {m : ℕ} {A : X → Matrix (Fin m) (Fin m) ℝ}, Continuous A →
      (∀ x, IsUnit (A x).det) → Continuous fun x ↦ (A x)⁻¹ := fun {m A} hA hu ↦
    continuous_iff_continuousAt.2 fun x ↦ ContinuousAt.comp (g := Inv.inv) (f := A)
      (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (hu x).unit)) hA.continuousAt
  have hβ : Continuous fun x ↦ productRows (G x) (V x) :=
    ((inv ((hVc.matrix_transpose.matrix_mul hGc).matrix_mul hVc)
      fun x ↦ isUnit_det_transpose_mul_mul (hG x) (hV x)).matrix_mul
        hVc.matrix_transpose).matrix_mul hGc
  have hGi := inv hGc fun x ↦ (isUnit_iff_isUnit_det _).1 (hG x).isUnit
  have hε : Continuous fun x ↦ meetFactor (R x) (G x) (V x) := by
    refine (continuous_const.add (continuous_finsetSum _ fun i _ ↦ ?_)).inv₀ fun x ↦
      (add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun _ _ ↦ dualBound_nonneg (hG x) _)).ne'
    have hRi : Continuous fun x ↦ R x i := (continuous_apply i).comp hR
    have hS : Continuous fun x ↦ dualPairing (R x i) (V x) :=
      (hRi.matrix_mul hVc).add (hRi.matrix_mul hVc).matrix_transpose
    have hdet : ∀ x, IsUnit (dualPairing (R x i) (V x)).det := fun x ↦ by
      refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun c c' he ↦ ?_)
      by_contra hne
      have h := hp x i (c - c') (sub_ne_zero.2 hne)
      have h0 : (c - c') ⬝ᵥ dualPairing (R x i) (V x) *ᵥ (c - c') = 0 := by
        rw [mulVec_sub, he, sub_self, dotProduct_zero]
      rw [dualPairing, add_mulVec, dotProduct_add, mulVec_transpose,
        dotProduct_comm (c - c') ((c - c') ᵥ* _), ← dotProduct_mulVec,
        dotProduct_comm (c - c') ((R x i * V x) *ᵥ _)] at h0
      linarith
    exact (continuous_const.mul ((inv hS hdet).matrix_trace.pow 2)).mul
      ((hRi.matrix_mul hGi).matrix_mul hRi.matrix_transpose).matrix_trace
  exact (hGc.sub ((hGc.matrix_mul hVc).matrix_mul hβ)).sub
    (hε.smul (hβ.matrix_transpose.matrix_mul hβ))

end Model

end TangleGeneral.Higher

end
