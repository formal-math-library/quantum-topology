import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Slope

/-!
# Forms matched with framing rows in any coordinates of a plane

In coordinates of a tangent plane a symmetric form is matched with rows `β` of a framing for rows
`R` of the horizontal coordinates when their pairing is positive where it is not and it has as
many negative directions as rows.  Then it is positive on the kernel of `β` and negative on the
orthogonal of that kernel.  The inner products for which the two are orthogonal form a convex set
with an explicit member, and for fixed form and `R` the rows `β` form a convex set containing `R`.

## Main definitions

* `TangleGeneral.Higher.IsMatchedForm R β H`: matched forms.
* `TangleGeneral.Higher.negProjection β H`, `reflectForm β H`: the projection and the product.
* `TangleGeneral.Higher.IsCompatible β H g`: the inner products making the two orthogonal.

## Main results

* `TangleGeneral.Higher.IsMatchedForm.neg_of_orth`, `posDef_reflectForm`.
* `TangleGeneral.Higher.IsMatchedForm.lineRows`: the line of rows to `R`.
* `TangleGeneral.Higher.isCompatible_reflectForm`, `convex_setOf_isCompatible`.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ}

/-- A symmetric form matched with rows of a framing: where it is not positive the pairing is, and
it is negative on as many directions as rows. -/
structure IsMatchedForm (R β : Matrix (Fin j) (Fin d) ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Prop where
  /-- The form is symmetric. -/
  symm : Hᵀ = H
  /-- The pairing is positive where it is not. -/
  slope : IsSlopeForm R β H
  /-- It is negative on as many directions as rows. -/
  exists_neg : ∃ V : Matrix (Fin d) (Fin j) ℝ, ∀ c, c ≠ 0 → (V *ᵥ c) ⬝ᵥ H *ᵥ (V *ᵥ c) < 0

/-- The projection to the orthogonal of the kernel of the rows along it. -/
def negProjection (β : Matrix (Fin j) (Fin d) ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  H⁻¹ * βᵀ * (β * H⁻¹ * βᵀ)⁻¹ * β

/-- The form with the sign changed on the orthogonal of the kernel of the rows. -/
def reflectForm (β : Matrix (Fin j) (Fin d) ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  H - (2 : ℝ) • (βᵀ * (β * H⁻¹ * βᵀ)⁻¹ * β)

/-- An inner product for which the kernel of the rows and its orthogonal for the form are
orthogonal. -/
def IsCompatible (β : Matrix (Fin j) (Fin d) ℝ) (H g : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ u w, β *ᵥ u = 0 → (∀ z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ w = 0) → u ⬝ᵥ g *ᵥ w = 0

/-- Compatible inner products form a convex set. -/
theorem convex_setOf_isCompatible (β : Matrix (Fin j) (Fin d) ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Convex ℝ {g | IsCompatible β H g} := fun g hg g' hg' a b _ _ _ u w hu hw ↦ by
  simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, hg u w hu hw, hg' u w hu hw]

variable {R β : Matrix (Fin j) (Fin d) ℝ} {H : Matrix (Fin d) (Fin d) ℝ}

namespace IsMatchedForm

variable (h : IsMatchedForm R β H)
include h

/-- The form is symmetric in its arguments. -/
theorem dotProduct_comm_mulVec (x y : Fin d → ℝ) : x ⬝ᵥ H *ᵥ y = y ⬝ᵥ H *ᵥ x := by
  conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, h.symm, dotProduct_comm]

/-- It is positive on the kernel of the rows. -/
theorem pos_of_mulVec_eq_zero {u : Fin d → ℝ} (hu : β *ᵥ u = 0) (hne : u ≠ 0) :
    0 < u ⬝ᵥ H *ᵥ u := by
  by_contra hle
  simpa [hu] using h.slope u hne (not_lt.1 hle)

/-- The rows are invertible on its negative directions. -/
theorem isUnit_det_mul {V : Matrix (Fin d) (Fin j) ℝ}
    (hV : ∀ c, c ≠ 0 → (V *ᵥ c) ⬝ᵥ H *ᵥ (V *ᵥ c) < 0) : IsUnit (β * V).det := by
  refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun c c' he ↦ ?_)
  by_contra hne
  have hc := hV (c - c') (sub_ne_zero.2 hne)
  have hz : β *ᵥ (V *ᵥ (c - c')) = 0 := by rw [mulVec_mulVec, mulVec_sub, he, sub_self]
  rcases eq_or_ne (V *ᵥ (c - c')) 0 with h0 | h0
  · simp [h0] at hc
  · exact (h.pos_of_mulVec_eq_zero hz h0).not_gt hc

/-- **It is negative on the orthogonal of the kernel of the rows.** -/
theorem neg_of_orth {w : Fin d → ℝ} (hw : w ≠ 0)
    (horth : ∀ z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ w = 0) : w ⬝ᵥ H *ᵥ w < 0 := by
  obtain ⟨V, hV⟩ := h.exists_neg
  by_contra hnonneg
  set c := (β * V)⁻¹ *ᵥ (β *ᵥ w) with hc
  set z := w - V *ᵥ c with hzdef
  have hz : β *ᵥ z = 0 := by
    rw [hzdef, mulVec_sub, mulVec_mulVec, hc, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (h.isUnit_det_mul hV), Matrix.one_mul, sub_self]
  have hzz : 0 ≤ z ⬝ᵥ H *ᵥ z := by
    rcases eq_or_ne z 0 with h0 | h0
    · simp [h0]
    · exact (h.pos_of_mulVec_eq_zero hz h0).le
  have hu : V *ᵥ c = w - z := (sub_sub_cancel _ _).symm
  have hc0 : c = 0 := by
    by_contra hne
    have := hV c hne
    rw [hu] at this
    simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, h.dotProduct_comm_mulVec w z,
      horth z hz] at this
    linarith
  have hzw : z = w := by rw [hzdef, hc0, mulVec_zero, sub_zero]
  exact (h.pos_of_mulVec_eq_zero (hzw ▸ hz) hw).ne' (horth w (hzw ▸ hz))

/-- The form is nondegenerate. -/
theorem isUnit_det : IsUnit H.det := by
  refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun x y he ↦ ?_)
  by_contra hne
  have hw : H *ᵥ (x - y) = 0 := by rw [mulVec_sub, he, sub_self]
  have := h.neg_of_orth (sub_ne_zero.2 hne) fun z _ ↦ by rw [hw, dotProduct_zero]
  simp [hw] at this

/-- A vector orthogonal to the kernel, given by values on the rows, in coordinates. -/
theorem orth_inv_mulVec (c : Fin j → ℝ) (z : Fin d → ℝ) (hz : β *ᵥ z = 0) :
    z ⬝ᵥ H *ᵥ ((H⁻¹ * βᵀ) *ᵥ c) = 0 := by
  rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ h.isUnit_det, Matrix.one_mul,
    dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hz, zero_dotProduct]

/-- The inverse form of independent rows is nondegenerate. -/
theorem isUnit_det_inv : IsUnit (β * H⁻¹ * βᵀ).det := by
  obtain ⟨V, hV⟩ := h.exists_neg
  refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun c c' he ↦ ?_)
  set n := (H⁻¹ * βᵀ) *ᵥ (c - c') with hn
  have hz : β *ᵥ n = 0 := by
    rw [hn, mulVec_mulVec, ← Matrix.mul_assoc, mulVec_sub, he, sub_self]
  have hn0 : n = 0 := by
    by_contra hne
    exact (h.pos_of_mulVec_eq_zero hz hne).not_gt
      (h.neg_of_orth hne fun z hz' ↦ h.orth_inv_mulVec _ z hz')
  have hb : βᵀ *ᵥ (c - c') = 0 := by
    have := congrArg (H *ᵥ ·) hn0
    simpa [hn, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ h.isUnit_det] using this
  have hu := (isUnit_iff_isUnit_det _).2 (h.isUnit_det_mul hV)
  refine sub_eq_zero.1 (mulVec_injective_iff_isUnit.2 (isUnit_transpose _ |>.2 hu)
    ((?_ : (β * V)ᵀ *ᵥ (c - c') = 0).trans (mulVec_zero _).symm))
  rw [transpose_mul, ← mulVec_mulVec, hb, mulVec_zero]

/-- The projection keeps the products with the rows. -/
theorem mul_negProjection : β * negProjection β H = β := by
  rw [negProjection, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ h.isUnit_det_inv, Matrix.one_mul]

/-- Its values are orthogonal to the kernel of the rows. -/
theorem orth_negProjection (u z : Fin d → ℝ) (hz : β *ᵥ z = 0) :
    z ⬝ᵥ H *ᵥ (negProjection β H *ᵥ u) = 0 := by
  rw [negProjection, Matrix.mul_assoc (H⁻¹ * βᵀ), ← mulVec_mulVec u (H⁻¹ * βᵀ)]
  exact h.orth_inv_mulVec _ z hz

/-- The form of the products with the rows is the form of the projection. -/
theorem mul_negProjection_eq : H * negProjection β H = βᵀ * (β * H⁻¹ * βᵀ)⁻¹ * β := by
  rw [negProjection, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_nonsing_inv _ h.isUnit_det, Matrix.one_mul]

/-- **The changed form is an inner product.** -/
theorem posDef_reflectForm : (reflectForm β H).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun u hu ↦ ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [reflectForm, transpose_mul, transpose_nonsing_inv, h.symm, Matrix.mul_assoc]
  set v := negProjection β H *ᵥ u
  set z := u - v with hzdef
  have hz : β *ᵥ z = 0 := by
    rw [hzdef, mulVec_sub, mulVec_mulVec, h.mul_negProjection, sub_self]
  have hzv := h.orth_negProjection u z hz
  have e : u ⬝ᵥ reflectForm β H *ᵥ u = z ⬝ᵥ H *ᵥ z - v ⬝ᵥ H *ᵥ v := by
    rw [reflectForm, ← h.mul_negProjection_eq, sub_mulVec, smul_mulVec, ← mulVec_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, show u = z + v from (sub_add_cancel u v).symm]
    rw [show negProjection β H *ᵥ (z + v) = v by rw [hzdef, sub_add_cancel]]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, h.dotProduct_comm_mulVec v z]
    ring
  rw [star_trivial, e]
  rcases eq_or_ne z 0 with hz0 | hz0
  · have hv : v ≠ 0 := fun h0 ↦ hu (by rw [← sub_add_cancel u v, ← hzdef, hz0, h0, add_zero])
    have := h.neg_of_orth hv fun z' hz' ↦ h.orth_negProjection u z' hz'
    simp [hz0]
    linarith
  · have hpos := h.pos_of_mulVec_eq_zero hz hz0
    rcases eq_or_ne v 0 with hv | hv
    · simpa [hv] using hpos
    · linarith [h.neg_of_orth hv fun z' hz' ↦ h.orth_negProjection u z' hz']

/-- **The line of rows to those of the coordinates stays matched.** -/
theorem lineRows {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsMatchedForm R ((1 - t) • β + t • R) H := by
  refine ⟨h.symm, fun u hu hle ↦ ?_, h.exists_neg⟩
  have hp := h.slope u hu hle
  have hR : R *ᵥ u ≠ 0 := fun h0 ↦ by simp [h0] at hp
  simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  exact (convex_Ioi (0 : ℝ)) hp (dotProduct_self_pos (d := j) hR) (sub_nonneg.2 ht.2) ht.1
    (by ring)

end IsMatchedForm

/-- It is compatible. -/
theorem isCompatible_reflectForm : IsCompatible β H (reflectForm β H) := fun u w hu hw ↦ by
  rw [reflectForm, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hw u hu,
    Matrix.mul_assoc βᵀ, ← mulVec_mulVec w βᵀ, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose, hu, zero_dotProduct, smul_zero, sub_zero]

end TangleGeneral.Higher
