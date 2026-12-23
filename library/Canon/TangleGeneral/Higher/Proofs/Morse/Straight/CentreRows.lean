import Canon.TangleGeneral.Higher.Proofs.Charts.Rows
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.DataPath
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.MatchedData

/-!
# The rows of matched marks vary continuously

In a frame orthonormal for the product the negative directions of a matched form are the only
projection of their rank, and the rows are the covectors projected to them.  So where plane, form
and mark vary continuously the rows of the matched marks do.

## Main results

* `TangleGeneral.Higher.IsMatchedMark.rows_eq`: the rows in an orthonormal frame.
* `TangleGeneral.Higher.IsMatchedMark.rows_unique`: they are unique.
* `TangleGeneral.Higher.continuous_rows_of_isMatchedMark`: they vary continuously.
-/

open Matrix Set Filter Topology CobordismGeneral

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ}

/-- The first covectors on a plane, as a matrix. -/
def covectorRows (hj : j ≤ n) (L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ) (w : Mark k n) :
    Matrix (Fin j) (Fin (n + 1)) ℝ :=
  Matrix.of (fun i : Fin j ↦ w.1 (i.castLE (hj.trans n.le_succ))) * L

variable {hj : j ≤ n} {R β : Matrix (Fin j) (Fin (n + 1)) ℝ}
  {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ} {w : Mark k n}
  {E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- **The rows in an orthonormal frame** are the covectors projected to the negative directions,
whose projection is the only one of its rank. -/
theorem IsMatchedMark.rows_eq (h : IsMatchedMark hj R β H L w)
    (hE : Eᵀ * (Lᵀ * w.2.1.1 * L) * E = 1) :
    β * E = covectorRows hj L w * E * rowProjection (β * E) ∧
      IsNegativeProjection (Eᵀ * H * E) j (rowProjection (β * E)) ∧
      ∀ Q, IsNegativeProjection (Eᵀ * H * E) j Q → Q = rowProjection (β * E) := by
  obtain ⟨hal, -, hB, horth⟩ := h.isMatchedForm.isAlignedForm_frame h.isCompatible hE
  set H' := Eᵀ * H * E with hH'
  let J : CriticalData (n + 1) :=
    { hessian := fun u v ↦ u ⬝ᵥ H' *ᵥ v
      cubic := fun _ ↦ 0
      slope := fun _ ↦ 0
      label := fun _ ↦ 0 }
  have hJH : J.hessianMatrix = H' := Matrix.ext fun a b ↦ by
    show Pi.single a 1 ⬝ᵥ H' *ᵥ Pi.single b 1 = _
    rw [mulVec_single_one, single_one_dotProduct]
    rfl
  have hJ : J.IsRegular := ⟨fun u v ↦ by rw [hJH], by rw [hJH]; exact hal.symm, by simp [J]⟩
  obtain ⟨hspl, hpos⟩ := isSplitting_of_isAlignedForm hJ (hJH ▸ hal) hB
  obtain ⟨hP, -⟩ := hspl.isNegativeProjection hJ fun u hu ↦ by
    rcases eq_or_ne u 0 with rfl | hne
    · simp [J]
    · exact (hpos u hu hne).le
  rw [LinearMap.toMatrix'_toLin', hJH] at hP
  have hoff : IsPositiveOff H' (rowProjection (β * E)) := fun v hv hne ↦
    hpos v (by simpa using hv) hne
  refine ⟨ext_of_mulVec_single fun a ↦ funext fun i ↦ ?_, hP,
    fun Q hQ ↦ hP.eq_of_isPositiveOff hQ hoff⟩
  set y := Pi.single (M := fun _ ↦ ℝ) a 1
  set x := rowProjection (β * E) *ᵥ y
  have hx : ∀ z, β *ᵥ z = 0 → z ⬝ᵥ H *ᵥ (E *ᵥ x) = 0 := fun z hz ↦ by
    have e : x = (β * E)ᵀ *ᵥ (((β * E) * (β * E)ᵀ)⁻¹ *ᵥ ((β * E) *ᵥ y)) := by
      simp [x, rowProjection, mulVec_mulVec, Matrix.mul_assoc]
    rw [e]
    exact horth _ z hz
  rw [← mulVec_mulVec _ (covectorRows hj L w * E), ← mulVec_mulVec x, covectorRows,
    ← mulVec_mulVec (E *ᵥ x)]
  refine Eq.trans ?_ (h.agree i _ hx).symm
  rw [mulVec_mulVec, mulVec_mulVec, mul_rowProjection hB]

/-- **Orthonormal frames in the coordinates of planes vary continuously.** -/
theorem exists_continuous_orthoFrame {X : Type*} [TopologicalSpace X]
    {Lx : X → Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ}
    {Px : X → Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ} {wx : X → Mark k n}
    (hL : Continuous Lx) (hP : Continuous Px) (hw : Continuous wx)
    (hPL : ∀ x, Px x * Lx x = 1) : ∃ E : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Continuous E ∧ ∀ x, (E x)ᵀ * ((Lx x)ᵀ * (wx x).2.1.1 * Lx x) * E x = 1 := by
  obtain ⟨e, hec, hortho, hspan⟩ := exists_continuous_orthoFamily hw
    (u := fun x i ↦ (Lx x).col i)
    (continuous_pi fun i ↦ continuous_pi fun a ↦
      (continuous_apply i).comp ((continuous_apply a).comp hL)) fun x ↦
      mulVec_injective_iff.1 fun u v huv ↦ by
        simpa [mulVec_mulVec, hPL x] using congrArg (Px x *ᵥ ·) huv
  let E : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun x ↦ Px x * (Matrix.of (e x))ᵀ
  have hEc : Continuous E := hP.matrix_mul (hec.matrix_transpose)
  have hfix : ∀ x, Lx x * E x = (Matrix.of (e x))ᵀ := fun x ↦ by
    refine ext_of_mulVec_single fun i ↦ ?_
    have hi := hspan x i
    rw [← range_mulVecLin] at hi
    obtain ⟨y, hy⟩ := hi
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one]
    show Lx x *ᵥ (Px x *ᵥ e x i) = e x i
    rw [← hy, mulVecLin_apply, mulVec_mulVec y (Px x), hPL, one_mulVec]
  have hE : ∀ x, (E x)ᵀ * ((Lx x)ᵀ * (wx x).2.1.1 * Lx x) * E x = 1 := fun x ↦ by
    rw [show (E x)ᵀ * ((Lx x)ᵀ * (wx x).2.1.1 * Lx x) * E x =
        (Lx x * E x)ᵀ * ((wx x).2.1.1 * (Lx x * E x)) by
      simp only [transpose_mul, Matrix.mul_assoc], hfix, transpose_transpose]
    ext a b
    refine Eq.trans ?_ (hortho x a b)
    simp only [weightedDot, Matrix.mul_apply, dotProduct, mulVec, Matrix.of_apply, transpose_apply]
  exact ⟨E, hEc, hE⟩

/-- **The rows of a matched mark are unique** on a plane with coordinates. -/
theorem IsMatchedMark.rows_unique {R' β' : Matrix (Fin j) (Fin (n + 1)) ℝ}
    {P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ} (hPL : P * L = 1)
    (h : IsMatchedMark hj R β H L w) (h' : IsMatchedMark hj R' β' H L w) : β = β' := by
  obtain ⟨E, -, hE⟩ := exists_continuous_orthoFrame (X := PUnit.{1}) (Lx := fun _ ↦ L)
    (Px := fun _ ↦ P) (wx := fun _ ↦ w) continuous_const continuous_const continuous_const
    fun _ ↦ hPL
  obtain ⟨e₁, -, hu₁⟩ := h.rows_eq (hE PUnit.unit)
  obtain ⟨e₂, hP₂, -⟩ := h'.rows_eq (hE PUnit.unit)
  have hu : IsUnit (E PUnit.unit).det := isUnit_det_of_left_inverse (hE PUnit.unit)
  have e : β * E PUnit.unit = β' * E PUnit.unit := by rw [e₁, e₂, hu₁ _ hP₂]
  simpa [Matrix.mul_assoc, mul_nonsing_inv _ hu] using congrArg (· * (E PUnit.unit)⁻¹) e

/-- **The rows of matched marks vary continuously.** -/
theorem continuous_rows_of_isMatchedMark {X : Type*} [TopologicalSpace X]
    {Rx βx : X → Matrix (Fin j) (Fin (n + 1)) ℝ}
    {Hx : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {Lx : X → Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ}
    {Px : X → Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ} {wx : X → Mark k n}
    (hH : Continuous Hx) (hL : Continuous Lx) (hP : Continuous Px) (hw : Continuous wx)
    (hPL : ∀ x, Px x * Lx x = 1)
    (h : ∀ x, IsMatchedMark hj (Rx x) (βx x) (Hx x) (Lx x) (wx x)) : Continuous βx := by
  obtain ⟨E, hEc, hE⟩ := exists_continuous_orthoFrame hL hP hw hPL
  have hQ : Continuous fun x ↦ rowProjection (βx x * E x) := continuous_iff_continuousAt.2 fun x ↦
    continuousAt_negativeProjection (Hf := fun x ↦ (E x)ᵀ * Hx x * E x)
      ((hEc.matrix_transpose.matrix_mul hH).matrix_mul hEc).continuousAt
      (.of_forall fun y ↦ ((h y).rows_eq (hE y)).2.1) ((h x).rows_eq (hE x)).2.2
  have hu : ∀ x, IsUnit (E x).det := fun x ↦ isUnit_det_of_left_inverse (hE x)
  have hβ : βx = fun x ↦
      covectorRows hj (Lx x) (wx x) * E x * rowProjection (βx x * E x) * (E x)⁻¹ :=
    funext fun x ↦ by
      rw [← ((h x).rows_eq (hE x)).1, Matrix.mul_assoc, mul_nonsing_inv _ (hu x), Matrix.mul_one]
  rw [hβ]
  have hc : Continuous fun x ↦ covectorRows hj (Lx x) (wx x) :=
    (continuous_pi fun i : Fin j ↦ (continuous_apply (i.castLE (hj.trans n.le_succ))).comp hw.fst
      ).matrix_mul hL
  exact ((hc.matrix_mul hEc).matrix_mul hQ).matrix_mul (continuous_matrix_inv hEc hu)

end TangleGeneral.Higher
