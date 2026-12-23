import Canon.TangleGeneral.Higher.Proofs.Classes.Slope
import Canon.TangleGeneral.Higher.Proofs.Cover.Twist.Marks
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.CentreRows
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.StagedMember

/-!
# Marks matched in a meet of slope classes

In the slope class of a matrix the slopes of a recorded vector are read after the matrix from its
scaled coordinates.  So the data of a mark at a critical point lie in the slope classes of finitely
many matrices, with the index of the step, exactly when the mark is matched with one set of rows
for the form and, for each matrix, the last rows of the scaled plane after it.

## Main definitions

* `TangleGeneral.Higher.scaledMeetRows hj g t L`: the last rows of the scaled plane after `g`.
* `TangleGeneral.Higher.IsMeetMark hj g β H L w`: marks matched in the meet.

## Main results

* `TangleGeneral.Higher.IsMeetMark.isSlopeStep`: matched marks give the data of every class.
* `TangleGeneral.Higher.exists_isMeetMark`: the data give matched marks.
* `TangleGeneral.Higher.SaddleGraph.good_slopeCondition_centre_of_isMeetMark`: the centres.
-/

open Matrix Set Canon.Bordism HigherBord CobordismGeneral

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {ι : Type*}

/-- The last rows of the scaled plane after a matrix. -/
def scaledMeetRows (hj : j ≤ n) (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (t : Fin (k + (n + 1)) → ℝ) (L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ) :
    Matrix (Fin j) (Fin (n + 1)) ℝ :=
  lastRows (g * (diagonal (fun r : Fin (k + n) ↦ Real.exp (t r.castSucc / 2)) *
    L.submatrix Fin.castSucc id)) hj

/-- With unchanged coordinates they are the scaled last rows. -/
theorem scaledMeetRows_one (hj : j ≤ n) (t : Fin (k + (n + 1)) → ℝ)
    (L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ) :
    scaledMeetRows hj 1 t L = scaledRows hj t (lastRows (L.submatrix Fin.castSucc id) hj) := by
  rw [scaledMeetRows, Matrix.one_mul, lastRows_diagonal_submatrix]

/-- **Marks matched in a meet**: with one set of rows for the rows of every matrix. -/
def IsMeetMark (hj : j ≤ n) (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (β : Matrix (Fin j) (Fin (n + 1)) ℝ) (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ) (w : Mark k n) : Prop :=
  ∀ i, IsMatchedMark hj (scaledMeetRows hj (g i) w.2.2 L) β H L w

variable {hj : j ≤ n} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {β : Matrix (Fin j) (Fin (n + 1)) ℝ}

/-- Among unchanged coordinates it is matched with the scaled last rows. -/
theorem IsMeetMark.isMatchedMark {H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ} {w : Mark k n}
    (h : IsMeetMark hj g β H L w) {i : ι} (hi : g i = 1) :
    IsMatchedMark hj (scaledRows hj w.2.2 (lastRows (L.submatrix Fin.castSucc id) hj)) β H L w := by
  rw [← scaledMeetRows_one, ← hi]
  exact h i

section Frame

variable {S : Set (Canon.Bordism.Ambient (n + 1))}
  {x : Canon.Bordism.Ambient (n + 1)} {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)} {w : Mark k n}
  {L : Matrix (Fin (k + (n + 1))) (Fin (n + 1)) ℝ}
  {E H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  (hf : IsOrthoFrame w.2.1 f) (hc : IsFrameChart S x f c)
  (hL : ∀ i r, (L * E) r i = coordVector (k := k) (f i) r)
  (hH : ∀ u v, (criticalData c (readLabels w f)).hessian u v = (E *ᵥ u) ⬝ᵥ H *ᵥ (E *ᵥ v))

/-- The data with the recorded vectors after a matrix. -/
def mulLabels (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (J : CriticalData (n + 1) (FramedLabel (k + n) n)) :
    CriticalData (n + 1) (FramedLabel (k + n) n) :=
  { J with label := (J.label.1, fun i ↦ M *ᵥ J.label.2 i) }

/-- A matrix reads the vectors after it as the identity does. -/
theorem slopeData_one_mulLabels (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (J : CriticalData (n + 1) (FramedLabel (k + n) n)) :
    slopeData 1 (mulLabels M J) = slopeData M J := by
  simp only [slopeData, mulLabels, ← rowVectors_mul, one_mul]

/-- The Hessian of the slope data does not see the matrix. -/
theorem hessianMatrix_slopeData_eq_one (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (J : CriticalData (n + 1) (FramedLabel (k + n) n)) :
    (slopeData M J).hessianMatrix =
      (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) J).hessianMatrix := by
  simp only [CriticalData.hessianMatrix, slopeData]

/-- The Morse index of the slope data does not see the matrix. -/
theorem isMorse_slopeData_of_one (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (J : CriticalData (n + 1) (FramedLabel (k + n) n))
    (h : (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) J).IsMorse j) :
    (slopeData M J).IsMorse j :=
  CriticalData.IsMorse.congr (J := slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) J)
    rfl rfl h

include hL in
/-- The vectors after the matrix are those of the plane after it. -/
theorem mulVec_normalFrame_eq_mul (M : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (i : Fin (n + 1))
    (r : Fin (k + n)) : (M *ᵥ normalFrame w.2.2 f i) r =
      (M * (diagonal (fun r : Fin (k + n) ↦ Real.exp (w.2.2 r.castSucc / 2)) *
        L.submatrix Fin.castSucc id) * E) r i := by
  rw [Matrix.mul_assoc M, Matrix.mul_apply]
  simp only [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (M r a * ·) ?_
  exact normalFrame_eq_mul hL i a

include hf hc hL hH in
/-- **Matched marks give the data of every class.** -/
theorem IsMeetMark.isSlopeStep (h : IsMeetMark hj g β H L w) (i : ι) :
    IsSlopeStep (g i) j (criticalData c (slopeLabels w f)) := by
  have key : IsSlopeStep (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) j
      (mulLabels (g i) (criticalData c (slopeLabels w f))) := by
    have hreg := isRegular_slopeData_criticalData (k := k) (w := w) hc (g i)
    rw [← slopeData_one_mulLabels] at hreg
    have hess : (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
        (mulLabels (g i) (criticalData c (slopeLabels w f)))).hessianMatrix = Eᵀ * H * E := by
      rw [slopeData_one_mulLabels, hessianMatrix_slopeData_eq_one]
      exact hessianMatrix_slopeData_criticalData hH
    refine isSlopeStep_of_isMatchedForm
      (J := mulLabels (g i) (criticalData c (slopeLabels w f)))
      (Lh := g i * (diagonal (fun r : Fin (k + n) ↦ Real.exp (w.2.2 r.castSucc / 2)) *
        L.submatrix Fin.castSucc id))
      (α := Matrix.of w.1 * L) (β := β) (H := H) (g := Lᵀ * w.2.1.1 * L) (E := E) hreg hj
      (h i).isMatchedForm (h i).isCompatible
      (transpose_mul_product_mul hf hL) (fun a u hu ↦ ?_) hess (fun a ↦ ?_) fun a r ↦ ?_
    rotate_right
    · exact mulVec_normalFrame_eq_mul hL (g i) a r
    · rw [← (h i).agree a u hu, ← mulVec_mulVec]
      rfl
    · funext b
      show w.1 a ⬝ᵥ coordVector (k := k) (f b) = _
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, dotProduct, Matrix.of_apply, ← hL]
  rwa [IsSlopeStep, slopeData_one_mulLabels] at key

include hf hc hL hH in
/-- **The data give matched marks** over coordinates of the plane. -/
theorem exists_isMeetMark (hj : j ≤ n) [Nonempty ι] (hsymm : Hᵀ = H)
    {P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ} (hPL : P * L = 1)
    (hm : (slopeData (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
      (criticalData c (slopeLabels w f))).IsMorse j)
    (hs : ∀ i, IsSlopeStep (g i) j (criticalData c (slopeLabels w f))) :
    ∃ β, IsMeetMark hj g β H L w := by
  have key : ∀ i, ∃ β, IsMatchedMark hj (scaledMeetRows hj (g i) w.2.2 L) β H L w := fun i ↦ by
    have hreg := isRegular_slopeData_criticalData (k := k) (w := w) hc (g i)
    have hm' := isMorse_slopeData_of_one (g i) (criticalData c (slopeLabels w f)) hm
    have hg := transpose_mul_product_mul hf hL
    obtain ⟨β, hβ, hcomp, hlab⟩ := isMatchedForm_of_isMorseSlope (E := E)
      (R := scaledMeetRows hj (g i) w.2.2 L) hreg hj hm'
      (((hs i).resolve_left (hm'.not_isInFiltration hreg le_rfl)).2).1 hsymm hg
      ((hessianMatrix_slopeData_eq_one (g i) _).trans
        (hessianMatrix_slopeData_criticalData hH)) fun u a ↦ by
        rw [← slopeData_one_mulLabels]
        exact lastRows_mulVec_eq_slope hj (mulVec_normalFrame_eq_mul hL (g i)) u a
    refine ⟨β, hβ, hcomp, fun a u hu ↦ ?_⟩
    obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse hg)) u
    rw [← hlab a v hu, mulVec_mulVec]
    show _ = readLabels w f _ ⬝ᵥ v
    rw [show L * E = Matrix.of (fun r i ↦ coordVector (k := k) (f i) r) from
      Matrix.ext fun r i ↦ hL i r, dotProduct_mulVec]
    rfl
  choose β hβ using key
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨β i₀, fun i ↦ ?_⟩
  rw [(hβ i₀).rows_unique hPL (hβ i)]
  exact hβ i

end Frame

namespace SaddleGraph

variable {l : ℕ} (Γ : SaddleGraph k n j l) (s : ExtSimplex l)
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
  {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n}
  (hU : ∀ q ∈ U, ∃ v, q.2 = Γ.point v s)
  (hw : IsMeetMark hj g β (Γ.hessianMatrix s) (Γ.planeMatrix s + Γ.tiltMatrix s) w)
include hU hw

/-- **A mark matched in the meet at a centre is good for each of its classes.** -/
theorem good_slopeCondition_centre_of_isMeetMark (i : ι) :
    (slopeCondition k n (g i) j).Good U e w := fun f hf c hc hcrit ↦ by
  obtain ⟨E, -, hframe, hH⟩ := Γ.exists_criticalData_centre s
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨v, hv⟩ := hU q hq
      exact ⟨v, (congrArg Prod.snd ((prependTimesEquiv k (n + 1)).symm_apply_apply q)).trans hv⟩)
    hf hc hcrit (readLabels w f)
  have hE : ∀ u, E.toLinearMap.toMatrix' *ᵥ u = E u := fun u ↦ LinearMap.toMatrix'_mulVec _ u
  refine hw.isSlopeStep hf hc (E := E.toLinearMap.toMatrix') (fun a r ↦ ?_)
    (fun u v ↦ by rw [hH, hE, hE]) i
  have h := congrFun (hframe (Pi.single a 1)) r
  rw [← hE, mulVec_mulVec, mulVec_single_one] at h
  simpa [Pi.single_apply, ite_apply] using h.symm

end SaddleGraph

end TangleGeneral.Higher

end
