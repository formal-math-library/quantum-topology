import Canon.TangleGeneral.Higher.Proofs.Classes.Basic
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.AmbientProduct
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.FormPath
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Smooth

/-!
# Marks with matched data

At a critical point the data of a mark are matched with rows where in coordinates of the plane the
form is, the product restricts to a compatible one and the first covectors agree with the rows on
the negative directions.  For fixed form and rows such marks are convex.  So a mark goes straight
to the one built from its rows.  Weights of a mark scale the rows, which changes neither their
kernel nor its orthogonal, so forms stay matched with them.  Marks depend continuously on all data.

## Main definitions

* `TangleGeneral.Higher.IsMatchedMark R β H L w`: marks with matched data.
* `TangleGeneral.Higher.lineMark`, `targetMark`: straight lines of marks, the built marks.
* `TangleGeneral.Higher.IsAxisModel R W H`: forms with the signs of the axes of rows.
* `TangleGeneral.Higher.scaledRows`: rows scaled as weights of the coordinates do.

## Main results

* `TangleGeneral.Higher.IsMatchedMark.lineMark`, `isMatchedMark_targetMark`: they are matched.
* `TangleGeneral.Higher.continuous_lineMark`, `continuous_targetMark`: continuity.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ}

/-- Marks whose data on a plane are matched with rows. -/
structure IsMatchedMark (hj : j ≤ n) (R β : Matrix (Fin j) (Fin (n + 1)) ℝ)
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ) (w : Mark k n) : Prop where
  /-- The form is matched with the rows. -/
  isMatchedForm : IsMatchedForm R β H
  /-- The product restricts to a compatible one. -/
  isCompatible : IsCompatible β H (Lᵀ * w.2.1.1 * L)
  /-- The covectors agree with the rows on the negative directions. -/
  agree : ∀ (i : Fin j) (u : Fin (n + 1) → ℝ), (∀ z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ u = 0) →
    w.1 (i.castLE (hj.trans n.le_succ)) ⬝ᵥ L *ᵥ u = (β *ᵥ u) i

/-- A convex combination of inner products is one. -/
theorem posDef_line {m : ℕ} {G G' : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (hG' : G'.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((1 - t) • G + t • G').PosDef := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simpa using hG
  rcases ht.2.eq_or_lt with rfl | ht1
  · simpa using hG'
  exact (hG.smul (sub_pos.2 ht1)).add (hG'.smul ht0)

/-- The number in the unit interval next to a given one. -/
def clampUnit (t : ℝ) : ℝ := (projIcc 0 1 zero_le_one t : ℝ)

/-- It is in the unit interval. -/
theorem clampUnit_mem (t : ℝ) : clampUnit t ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one t).2

/-- Below the interval it is zero. -/
theorem clampUnit_of_nonpos {t : ℝ} (h : t ≤ 0) : clampUnit t = 0 := by
  rw [clampUnit, projIcc_of_le_left _ h]

/-- Above the interval it is one. -/
theorem clampUnit_of_one_le {t : ℝ} (h : 1 ≤ t) : clampUnit t = 1 := by
  rw [clampUnit, projIcc_of_right_le _ h]

/-- It is continuous. -/
theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_subtype_val.comp continuous_projIcc

/-- The straight line of marks, standing outside the unit interval. -/
def lineMark (w w' : Mark k n) (t : ℝ) : Mark k n :=
  ((1 - clampUnit t) • w.1 + clampUnit t • w'.1,
    ⟨(1 - clampUnit t) • w.2.1.1 + clampUnit t • w'.2.1.1,
      posDef_line w.2.1.2 w'.2.1.2 (clampUnit_mem t)⟩,
    (1 - clampUnit t) • w.2.2 + clampUnit t • w'.2.2)

/-- It starts at the first mark. -/
theorem lineMark_of_nonpos (w w' : Mark k n) {t : ℝ} (h : t ≤ 0) : lineMark w w' t = w := by
  simp [lineMark, clampUnit_of_nonpos h]

/-- It ends at the second. -/
theorem lineMark_of_one_le (w w' : Mark k n) {t : ℝ} (h : 1 ≤ t) : lineMark w w' t = w' := by
  simp [lineMark, clampUnit_of_one_le h]

variable {hj : j ≤ n} {R β : Matrix (Fin j) (Fin (n + 1)) ℝ}
  {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ}
  {P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ}

/-- **Matched marks are convex** for fixed form and rows. -/
theorem IsMatchedMark.lineMark {w w' : Mark k n} (h : IsMatchedMark hj R β H L w)
    (h' : IsMatchedMark hj R β H L w') (t : ℝ) :
    IsMatchedMark hj R β H L (lineMark w w' t) := by
  have ht := clampUnit_mem t
  refine ⟨h.isMatchedForm, ?_, fun i u hu ↦ ?_⟩
  · simp only [TangleGeneral.Higher.lineMark, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]
    exact convex_setOf_isCompatible β H h.isCompatible h'.isCompatible (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 _)
  · simp only [TangleGeneral.Higher.lineMark, Pi.add_apply, Pi.smul_apply, add_dotProduct,
      smul_dotProduct, h.agree i u hu, h'.agree i u hu, smul_eq_mul]
    ring

/-- The mark built from rows: they on the plane, the product which changes the sign of the form
on its negative directions, and given weights. -/
def targetMark (L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ)
    (P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ) (h : IsMatchedForm R β H)
    (t : Fin (k + (n + 1)) → ℝ) : Mark k n :=
  (fun a ↦ if ha : (a : ℕ) < j then (β * P) ⟨a, ha⟩ else 0,
    ⟨extendProduct L P 1 (reflectForm β H), posDef_extendProduct PosDef.one h.posDef_reflectForm⟩,
    t)

/-- **The built mark is matched.** -/
theorem isMatchedMark_targetMark (hj : j ≤ n) (hPL : P * L = 1) (h : IsMatchedForm R β H)
    (t : Fin (k + (n + 1)) → ℝ) : IsMatchedMark hj R β H L (targetMark L P h t) := by
  refine ⟨h, ?_, fun i u _ ↦ ?_⟩
  · simp only [targetMark, transpose_mul_extendProduct_mul hPL]
    exact isCompatible_reflectForm
  · simp only [targetMark, Fin.val_castLE, i.isLt, dif_pos, Fin.eta]
    show ((β * P) *ᵥ (L *ᵥ u)) i = _
    rw [mulVec_mulVec, Matrix.mul_assoc, hPL, Matrix.mul_one]

/-- It reads rows and form only. -/
theorem targetMark_congr {R' β' : Matrix (Fin j) (Fin (n + 1)) ℝ}
    {H' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {L' : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ} (hβ : β = β') (hH : H = H') (hL : L = L')
    (h : IsMatchedForm R β H) (h' : IsMatchedForm R' β' H') {t t' : Fin (k + (n + 1)) → ℝ}
    (ht : t = t') : targetMark L P h t = targetMark L' P h' t' := by
  subst hβ hH hL ht
  rfl

/-- Models for the second stretch: symmetric, positive on the kernel of the rows and negative on
their axes. -/
structure IsAxisModel (R : Matrix (Fin j) (Fin (n + 1)) ℝ)
    (W : Matrix (Fin (n + 1)) (Fin j) ℝ) (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Prop where
  /-- The axes are read by the rows. -/
  mul_eq_one : R * W = 1
  /-- The form is symmetric. -/
  symm : Hᵀ = H
  /-- It is positive on the kernel of the rows. -/
  pos : ∀ u, R *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ H *ᵥ u
  /-- It is negative on the axes. -/
  neg : ∀ c, c ≠ 0 → (W *ᵥ c) ⬝ᵥ H *ᵥ (W *ᵥ c) < 0

variable (hj) in
/-- The rows for the last `j` horizontal coordinates scaled as weights of the coordinates do. -/
def scaledRows (t : Fin (k + (n + 1)) → ℝ)
    (R : Matrix (Fin j) (Fin (n + 1)) ℝ) : Matrix (Fin j) (Fin (n + 1)) ℝ :=
  diagonal (fun i : Fin j ↦
    Real.exp (t (⟨k + n - j + i, by omega⟩ : Fin (k + n)).castSucc / 2)) * R

/-- **Scales keep forms matched with their rows.** -/
theorem IsMatchedForm.scaledRows (h : IsMatchedForm R R H) (hj : j ≤ n)
    (t : Fin (k + (n + 1)) → ℝ) :
    IsMatchedForm (scaledRows hj t R) (scaledRows hj t R) H := by
  obtain ⟨V, hV⟩ := h.exists_neg
  refine isMatchedForm_of_signs h.symm (fun u hu hne ↦ h.pos_of_mulVec_eq_zero ?_ hne) hV
  rw [TangleGeneral.Higher.scaledRows, ← mulVec_mulVec] at hu
  refine funext fun i ↦ ?_
  have := congrFun hu i
  simp only [mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Real.exp_ne_zero, false_or] at this
  exact this

section Continuity

variable {X : Type*} [TopologicalSpace X]

/-- Inverses vary continuously where they exist. -/
theorem continuous_matrix_inv {m : ℕ} {M : X → Matrix (Fin m) (Fin m) ℝ} (hM : Continuous M)
    (hu : ∀ x, IsUnit (M x).det) : Continuous fun x ↦ (M x)⁻¹ :=
  continuous_iff_continuousAt.2 fun x ↦ (continuousAt_matrix_inv _ (by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hu x).ne_zero)).comp hM.continuousAt

/-- Lines of marks vary continuously. -/
theorem continuous_lineMark {w w' : X → Mark k n} {t : X → ℝ} (hw : Continuous w)
    (hw' : Continuous w') (ht : Continuous t) :
    Continuous fun x ↦ lineMark (w x) (w' x) (t x) := by
  have hc := continuous_clampUnit.comp ht
  exact (((continuous_const.sub hc).smul hw.fst).add (hc.smul hw'.fst)).prodMk
    (((((continuous_const.sub hc).smul (continuous_subtype_val.comp hw.snd.fst)).add
      (hc.smul (continuous_subtype_val.comp hw'.snd.fst))).subtype_mk _).prodMk
        (((continuous_const.sub hc).smul hw.snd.snd).add (hc.smul hw'.snd.snd)))

variable {Rx βx : X → Matrix (Fin j) (Fin (n + 1)) ℝ}
  {Hx : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {Lx : X → Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ}
  {Px : X → Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ} {tx : X → Fin (k + (n + 1)) → ℝ}

/-- **The built marks vary continuously.** -/
theorem continuous_targetMark (hβ : Continuous βx) (hH : Continuous Hx) (hL : Continuous Lx)
    (hP : Continuous Px) (ht : Continuous tx) (h : ∀ x, IsMatchedForm (Rx x) (βx x) (Hx x)) :
    Continuous fun x ↦ targetMark (Lx x) (Px x) (h x) (tx x) := by
  have hi := continuous_matrix_inv hH fun x ↦ (h x).isUnit_det
  have hg : Continuous fun x ↦ reflectForm (βx x) (Hx x) := by
    unfold reflectForm
    exact hH.sub (((hβ.matrix_transpose.matrix_mul (continuous_matrix_inv
      ((hβ.matrix_mul hi).matrix_mul hβ.matrix_transpose) fun x ↦ (h x).isUnit_det_inv)).matrix_mul
        hβ).const_smul (2 : ℝ))
  refine (continuous_pi fun a ↦ ?_).prodMk ((Continuous.subtype_mk ?_ _).prodMk ht)
  · by_cases ha : (a : ℕ) < j
    · simp only [dif_pos ha]
      exact (continuous_apply _).comp (hβ.matrix_mul hP)
    · simp only [dif_neg ha]
      exact continuous_const
  · unfold extendProduct
    fun_prop

end Continuity

end TangleGeneral.Higher
