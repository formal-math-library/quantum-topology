import Canon.TangleGeneral.Higher.Proofs.Birth.ModelAxisData

/-!
# The data along the axis in frames orthonormal for another product

Let a product take the span of the rows of an aligned birth form into itself, so that the span and
the zeros of the rows are orthogonal for it as well. In a frame orthonormal for this product,
whose image holds the span, the form with a multiple of the square of a row in the span is again
such a form over the rows, with the axis dual to the last of them and covectors which project to
them. So where the slopes allow it the data are in the class. The product plus a multiple of that
square is one.

## Main results

* `TangleGeneral.Higher.IsAlignedBirthForm.changedFrame`: the form in the frame is aligned.
* `TangleGeneral.Higher.isPairClass_of_changedFrame`: **the data are in the class.**
-/

open Matrix Set CobordismGeneral
open CobordismGeneral.Generation (rowDir)

noncomputable section

namespace TangleGeneral.Higher

variable {d m j : ℕ} {B : Matrix (Fin j) (Fin d) ℝ} {E : Matrix (Fin d) (Fin m) ℝ}
  {Q : Matrix (Fin d) (Fin d) ℝ}
  (hB : IsUnit (B * Bᵀ).det)
  (hspan : ∀ c, E *ᵥ (Eᵀ *ᵥ (Q *ᵥ (Bᵀ *ᵥ c))) = Bᵀ *ᵥ c)
  (hQB : ∀ c, rowProjection B *ᵥ (Q *ᵥ (Bᵀ *ᵥ c)) = Q *ᵥ (Bᵀ *ᵥ c))

/-- A vector of the span is the transposed rows applied to coefficients. -/
private theorem exists_eq_transpose_mulVec {x : Fin d → ℝ} (hx : rowProjection B *ᵥ x = x) :
    ∃ c, x = Bᵀ *ᵥ c :=
  ⟨(B * Bᵀ)⁻¹ *ᵥ (B *ᵥ x), by
    conv_lhs => rw [← hx, rowProjection, ← mulVec_mulVec, ← mulVec_mulVec]⟩

/-- A dot product with the transposed rows. -/
private theorem transpose_mulVec_dotProduct {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (c : Fin a → ℝ) (x : Fin b → ℝ) : (Aᵀ *ᵥ c) ⬝ᵥ x = c ⬝ᵥ A *ᵥ x := by
  rw [mulVec_transpose, ← dotProduct_mulVec]

include hB hspan

/-- The rows in the frame are independent. -/
theorem isUnit_det_changedFrame : IsUnit (B * E * (B * E)ᵀ).det := by
  refine (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 ?_)
  refine (injective_iff_map_eq_zero (B * E * (B * E)ᵀ).mulVecLin).2 fun c hc ↦ ?_
  have hc' : (B * E)ᵀ *ᵥ c = 0 := dotProduct_self_eq_zero.1 (by
    rw [transpose_mulVec_dotProduct, mulVec_mulVec]
    exact (congrArg (c ⬝ᵥ ·) hc).trans (dotProduct_zero c))
  have h0 : Bᵀ *ᵥ c = 0 := dotProduct_self_eq_zero.1 (by
    conv_lhs => arg 2; rw [← hspan c]
    rw [transpose_mulVec_dotProduct, mulVec_mulVec, ← transpose_mulVec_dotProduct, hc',
      zero_dotProduct])
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB))
    (show (B * Bᵀ) *ᵥ c = (B * Bᵀ) *ᵥ 0 by rw [← mulVec_mulVec, h0, mulVec_zero, mulVec_zero])

include hQB

/-- Vectors of the span go to the span of the rows in the frame. -/
theorem rowProjection_mulVec_changedFrame {x : Fin d → ℝ} (hx : rowProjection B *ᵥ x = x) :
    rowProjection (B * E) *ᵥ (Eᵀ *ᵥ (Q *ᵥ x)) = Eᵀ *ᵥ (Q *ᵥ x) := by
  obtain ⟨c, rfl⟩ := exists_eq_transpose_mulVec hx
  obtain ⟨c', hc'⟩ := exists_eq_transpose_mulVec (hQB c)
  rw [hc', mulVec_mulVec c', ← transpose_mul,
    rowProjection_mulVec_transpose (isUnit_det_changedFrame hB hspan)]

/-- **The projection in the frame is the projection to the span.** -/
theorem rowProjection_changedFrame (u : Fin m → ℝ) :
    rowProjection (B * E) *ᵥ u = Eᵀ *ᵥ (Q *ᵥ (rowProjection B *ᵥ (E *ᵥ u))) := by
  have hE := isUnit_det_changedFrame hB hspan
  set P := rowProjection B
  set w := Eᵀ *ᵥ (Q *ᵥ (P *ᵥ (E *ᵥ u))) with hw
  have hfix : rowProjection (B * E) *ᵥ w = w := rowProjection_mulVec_changedFrame hB hspan hQB
    (by rw [mulVec_mulVec, rowProjection_mul_self hB])
  have hval : (B * E) *ᵥ w = (B * E) *ᵥ u := by
    obtain ⟨c, hc⟩ := exists_eq_transpose_mulVec (B := B) (x := P *ᵥ (E *ᵥ u))
      (by rw [mulVec_mulVec, rowProjection_mul_self hB])
    rw [← mulVec_mulVec, hw, hc, hspan, ← hc, mulVec_mulVec, mul_rowProjection hB, mulVec_mulVec]
  rw [← hfix, rowProjection, ← mulVec_mulVec, ← mulVec_mulVec _ _ (B * E), ← hval, mulVec_mulVec,
    mulVec_mulVec]

/-- The dual vectors of the rows in the frame. -/
theorem dualRow_changedFrame (b : Fin j) :
    dualRow (B * E) b = Eᵀ *ᵥ (Q *ᵥ dualRow B b) := by
  have hfix := rowProjection_mulVec_changedFrame hB hspan hQB (rowProjection_mulVec_dualRow hB b)
  obtain ⟨c, hc⟩ := exists_eq_transpose_mulVec (rowProjection_mulVec_dualRow hB b)
  have hval : (B * E) *ᵥ (Eᵀ *ᵥ (Q *ᵥ dualRow B b)) = Pi.single b 1 := by
    rw [← mulVec_mulVec, hc, hspan, ← hc, mulVec_dualRow hB]
  rw [← hfix, rowProjection, ← mulVec_mulVec, hval, dualRow, mulVec_mulVec]

/-- The frame takes the dual vectors back to those of the rows. -/
theorem mulVec_dualRow_changedFrame (b : Fin j) :
    E *ᵥ dualRow (B * E) b = dualRow B b := by
  rw [dualRow_changedFrame hB hspan hQB]
  obtain ⟨c, hc⟩ := exists_eq_transpose_mulVec (rowProjection_mulVec_dualRow hB b)
  rw [hc, hspan]

/-- The frame takes the span of its rows to the span of the rows. -/
theorem rowProjection_mulVec_image {u : Fin m → ℝ} (hu : rowProjection (B * E) *ᵥ u = u) :
    rowProjection B *ᵥ (E *ᵥ u) = E *ᵥ u := by
  have he := rowProjection_changedFrame hB hspan hQB u
  obtain ⟨c, hc⟩ := exists_eq_transpose_mulVec (B := B) (x := rowProjection B *ᵥ (E *ᵥ u))
    (by rw [mulVec_mulVec, rowProjection_mul_self hB])
  conv_rhs => rw [← hu, he, hc, hspan, ← hc]

/-- **An aligned form is aligned in the frame.** -/
theorem IsAlignedBirthForm.changedFrame {H : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ}
    (hH : IsAlignedBirthForm B v H) (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0)
    (hinj : ∀ u, E *ᵥ u = 0 → u = 0) :
    IsAlignedBirthForm (B * E) (Eᵀ *ᵥ (Q *ᵥ v)) (Eᵀ * H * E) := by
  have hE := isUnit_det_changedFrame hB hspan
  have hEv : E *ᵥ (Eᵀ *ᵥ (Q *ᵥ v)) = v := by
    obtain ⟨c, hc⟩ := exists_eq_transpose_mulVec hv
    rw [hc, hspan]
  have hdot : ∀ u w, u ⬝ᵥ (Eᵀ * H * E) *ᵥ w = (E *ᵥ u) ⬝ᵥ H *ᵥ (E *ᵥ w) :=
    dotProduct_restrict H
  refine ⟨by simp [transpose_mul, hH.symm, Matrix.mul_assoc],
    by rw [← mulVec_mulVec, ← mulVec_mulVec, hEv, hH.kernel, mulVec_zero],
    fun c w hw ↦ ?_, fun c hne hperp ↦ ?_, fun w hw hw0 ↦ ?_⟩
  · obtain ⟨c', hc'⟩ := exists_eq_transpose_mulVec
      (rowProjection_mulVec_image hB hspan hQB (rowProjection_mulVec_transpose hE c))
    rw [hdot, hc']
    exact hH.orth c' _ (by rwa [mulVec_mulVec])
  · set u := (B * E)ᵀ *ᵥ c
    have hu : rowProjection (B * E) *ᵥ u = u := rowProjection_mulVec_transpose hE c
    have hx := rowProjection_mulVec_image hB hspan hQB hu
    rw [hdot]
    set a := (E *ᵥ u) ⬝ᵥ v / v ⬝ᵥ v with ha
    set x := E *ᵥ u - a • v with hxdef
    have hxv : rowProjection B *ᵥ x = x := by rw [hxdef, mulVec_sub, mulVec_smul, hx, hv]
    by_cases hx0 : x = 0
    · rw [hxdef, sub_eq_zero] at hx0
      have hu' : u = a • (Eᵀ *ᵥ (Q *ᵥ v)) := by
        conv_lhs => rw [← hu, rowProjection_changedFrame hB hspan hQB, hx, hx0]
        rw [mulVec_smul, mulVec_smul]
      refine absurd (dotProduct_self_eq_zero.1 (?_ : u ⬝ᵥ u = 0)) hne
      nth_rw 2 [hu']
      rw [dotProduct_smul, hperp, smul_zero]
    · obtain ⟨c', hc'⟩ := exists_eq_transpose_mulVec hxv
      have hlt := hH.neg c' (by rwa [← hc']) (by
        rw [← hc', hxdef, sub_dotProduct, smul_dotProduct, smul_eq_mul, ha,
          div_mul_cancel₀ _ (dotProduct_self_pos hv0).ne', sub_self])
      rw [← hc'] at hlt
      have hkv : ∀ y, v ⬝ᵥ H *ᵥ y = 0 := fun y ↦ by
        rw [dotProduct_mulVec, ← mulVec_transpose, hH.symm, hH.kernel, zero_dotProduct]
      rwa [show E *ᵥ u = x + a • v by rw [hxdef, sub_add_cancel], mulVec_add, mulVec_smul,
        hH.kernel, smul_zero, add_zero, add_dotProduct, smul_dotProduct, hkv, smul_zero, add_zero]
  · rw [hdot]
    exact hH.pos _ (by rwa [mulVec_mulVec]) fun h0 ↦ hw0 (hinj w h0)


omit hB hspan hQB

/-- A frame orthonormal for a product is injective. -/
theorem eq_zero_of_mulVec_eq_zero_of_frame (hE : Eᵀ * Q * E = 1) {u : Fin m → ℝ}
    (hu : E *ᵥ u = 0) : u = 0 := by
  rw [← one_mulVec u, ← hE, ← mulVec_mulVec, hu, mulVec_zero]

section Class

variable {k n i : ℕ} {ι : Type*} [Nonempty ι] {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {J : CriticalData (n + 1) (FramedLabel (k + n) n)} {B : Matrix (Fin (i + 1)) (Fin d) ℝ}
  {E : Matrix (Fin d) (Fin (n + 1)) ℝ} {R : ι → Matrix (Fin (i + 1)) (Fin d) ℝ}
  {r : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ} {c c' a : ℝ} {ℓ : Fin (i + 1) → Fin d → ℝ}

/-- **The data in a frame orthonormal for the other product are in the class**: the form plus a
multiple of the square of a row in the span, a cubic rising with this row, covectors which project
to the rows and slopes which allow the form and the most negative multiple. -/
theorem isPairClass_of_changedFrame (hi : i ≤ n) (hB : IsUnit (B * Bᵀ).det)
    (hE : Eᵀ * Q * E = 1) (hspan : ∀ x, E *ᵥ (Eᵀ *ᵥ (Q *ᵥ (Bᵀ *ᵥ x))) = Bᵀ *ᵥ x)
    (hQB : ∀ x, rowProjection B *ᵥ (Q *ᵥ (Bᵀ *ᵥ x)) = Q *ᵥ (Bᵀ *ᵥ x))
    (hH : IsAlignedBirthForm B (dualRow B (Fin.last i)) H)
    (hv : ∀ b, dualRow B (Fin.last i) ∈ slopeCone (R b) B) (hr : rowProjection B *ᵥ r = r)
    (hrv : 0 < r ⬝ᵥ dualRow B (Fin.last i))
    (hJH : ∀ u w, J.hessian u w =
      (E *ᵥ u) ⬝ᵥ H *ᵥ (E *ᵥ w) + c * ((r ⬝ᵥ E *ᵥ u) * (r ⬝ᵥ E *ᵥ w)))
    (hc : c ∈ uIcc 0 c') (hJC : ∀ u, J.cubic u = a * (r ⬝ᵥ E *ᵥ u) ^ 3) (ha : 0 < a)
    (hℓ : ∀ b, rowProjection B *ᵥ ℓ b = B b)
    (hlabel : ∀ b : Fin (i + 1), J.label.1 (b.castLE (Nat.succ_le_succ hi)) = Eᵀ *ᵥ ℓ b)
    (hR : ∀ b u e, (R b *ᵥ (E *ᵥ u)) e = (slopeData (g b) J).slope u (rowDir e))
    (hS : ∀ b, IsSlopeForm (R b) B H)
    (hc' : c' < 0 → ∀ b, IsSlopeForm (R b) B (H + c' • vecMulVec r r)) :
    IsPairClass g i J := by
  have hinj : ∀ u, E *ᵥ u = 0 → u = 0 := fun u ↦ eq_zero_of_mulVec_eq_zero_of_frame hE
  have hBE := isUnit_det_changedFrame hB hspan
  set v := dualRow B (Fin.last i)
  have hEv : E *ᵥ dualRow (B * E) (Fin.last i) = v :=
    mulVec_dualRow_changedFrame hB hspan hQB _
  have hv0 : v ≠ 0 := fun e ↦ by simp [e] at hrv
  have hrow : ∀ x : Fin (n + 1) → ℝ, (Eᵀ *ᵥ r) ⬝ᵥ x = r ⬝ᵥ E *ᵥ x :=
    transpose_mulVec_dotProduct E r
  -- a covector projects to the rows in the frame as soon as it agrees with them on the span
  have hproj : ∀ {x y : Fin d → ℝ}, rowProjection B *ᵥ x = y →
      rowProjection (B * E) *ᵥ (Eᵀ *ᵥ y) = Eᵀ *ᵥ y →
      rowProjection (B * E) *ᵥ (Eᵀ *ᵥ x) = Eᵀ *ᵥ y := fun {x y} hxy hy ↦ by
    refine sub_eq_zero.1 (dotProduct_self_eq_zero.1 ?_)
    set z := rowProjection (B * E) *ᵥ (Eᵀ *ᵥ x) - Eᵀ *ᵥ y with hz
    have hfix : rowProjection (B * E) *ᵥ z = z := by
      rw [hz, mulVec_sub, mulVec_mulVec, rowProjection_mul_self hBE, hy]
    have him := rowProjection_mulVec_image hB hspan hQB hfix
    nth_rw 1 [hz]
    rw [sub_dotProduct, rowProjection_dotProduct, hfix, transpose_mulVec_dotProduct,
      transpose_mulVec_dotProduct, ← hxy, rowProjection_dotProduct, him, sub_self]
  have hfixed : ∀ {x : Fin d → ℝ}, rowProjection B *ᵥ x = x →
      rowProjection (B * E) *ᵥ (Eᵀ *ᵥ x) = Eᵀ *ᵥ x := fun {x} hx ↦ by
    obtain ⟨e, rfl⟩ := exists_eq_transpose_mulVec hx
    rw [mulVec_mulVec e, ← transpose_mul, rowProjection_mulVec_transpose hBE]
  have hDH : (slopeData 1 J).hessianMatrix =
      Eᵀ * H * E + c • vecMulVec (Eᵀ *ᵥ r) (Eᵀ *ᵥ r) := by
    ext b e
    show J.hessian _ _ = _
    rw [hJH, ← hrow, ← hrow, ← dotProduct_restrict]
    simp [Matrix.mulVec_single, vecMulVec_apply, Matrix.add_apply]
  have hreg : (slopeData 1 J).IsRegular := by
    refine ⟨fun u w ↦ ?_, ?_, fun e u ↦ ?_⟩
    · show J.hessian u w = _
      rw [hJH, hDH, dotProduct_add_square_mulVec, dotProduct_restrict, hrow, hrow]
    · rw [hDH, transpose_add, transpose_smul, transpose_vecMulVec, transpose_mul, transpose_mul,
        transpose_transpose, hH.symm, Matrix.mul_assoc]
    · show J.cubic (e • u) = e ^ 3 * J.cubic u
      simp [hJC, mulVec_smul, mul_pow]
      ring
  have hfix : rowProjection B *ᵥ v = v := rowProjection_mulVec_dualRow hB _
  refine isPairClass_of_axisForm (R := fun b ↦ R b * E) (B := B * E) (r := Eᵀ *ᵥ r) (c := c)
    (m := c') hreg hi ?_ hBE (fun b ↦ ⟨rowProjection_mulVec_dualRow hBE _, ?_, ?_⟩)
    (hfixed hr) ?_ hDH hc (fun b ↦ ?_) ?_ (fun b u e ↦ ?_) (fun b u hu hle _ ↦ ?_)
    (fun hneg _ b u hu hle ↦ ?_)
  · rw [dualRow_changedFrame hB hspan hQB]
    exact hH.changedFrame hB hspan hQB hfix hv0 hinj
  · rw [← mulVec_mulVec, hEv]
    exact (hv b).2.1
  · exact dotProduct_self_pos fun e ↦ hv0 (by rw [← hEv, e, mulVec_zero])
  · rw [hrow, hEv]
    exact hrv.ne'
  · have e : (B * E) b = Eᵀ *ᵥ B b := funext fun q ↦ by
      simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
    rw [e, hlabel]
    refine hproj (hℓ b) (hfixed ?_)
    rw [show B b = Bᵀ *ᵥ Pi.single b 1 from funext fun q ↦ by simp [Matrix.mulVec_single],
      rowProjection_mulVec_transpose hB]
  · rw [hJC, hEv]
    exact mul_pos ha (pow_pos hrv 3)
  · rw [← mulVec_mulVec]
    exact hR b u e
  · rw [dotProduct_restrict] at hle
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hS b _ (fun h0 ↦ hu (hinj u h0)) hle
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine hc' hneg b _ (fun h0 ↦ hu (hinj u h0)) (le_of_eq_of_le ?_ hle)
    rw [dotProduct_add_square_mulVec, dotProduct_add_square_mulVec, dotProduct_restrict, hrow]

end Class

end TangleGeneral.Higher
