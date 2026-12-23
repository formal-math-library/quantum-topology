import Canon.TangleGeneral.Higher.Proofs.Meets.JetForms
import Canon.TangleGeneral.Higher.Proofs.Meets.MatchedMark

/-!
# The marks of jets of a meet

The plane of a jet is that of its frame with the factors undone, and the weights of its mark put
the factors back.  With rows chosen continuously in the matched data the mark built from these is
matched in the meet, with the form, over this plane.

## Main definitions

* `TangleGeneral.Higher.jetTangent q`: the frame with the factors undone.
* `TangleGeneral.Higher.jetWeights a`: the weights which put the factors back.
* `TangleGeneral.Higher.meetRows hj g`: rows chosen continuously in the matched data.
* `TangleGeneral.Higher.jetMark hj g q P`: **the mark.**

## Main results

* `TangleGeneral.Higher.isMeetMark_jetMark`: **it is matched in the meet.**
-/

open Matrix Set

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {ι : Type*}

/-- **The frame of a jet with the factors undone.** -/
def jetTangent (q : JetData k n) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (horizontalIncl k n).comp ((ContinuousLinearMap.mul ℝ (Fin (k + n) → ℝ) q.2.1).comp q.1)

/-- Its horizontal values. -/
theorem jetTangent_castSucc (q : JetData k n) (v : Fin (n + 1) → ℝ) (r : Fin (k + n)) :
    jetTangent q v r.castSucc = q.2.1 r * q.1 v r := by
  simp [jetTangent, horizontalIncl]

/-- It is horizontal. -/
theorem jetTangent_last (q : JetData k n) (v : Fin (n + 1) → ℝ) :
    jetTangent q v (Fin.last (k + n)) = 0 := by
  simp [jetTangent, horizontalIncl]

/-- It moves continuously. -/
theorem continuous_jetTangent : Continuous (jetTangent (k := k) (n := n)) :=
  continuous_const.clm_comp
    (((ContinuousLinearMap.mul ℝ (Fin (k + n) → ℝ)).continuous.comp
      continuous_snd.fst).clm_comp continuous_fst)

/-- **The weights which put factors back.** -/
def jetWeights (a : Fin (k + n) → ℝ) : Fin (k + (n + 1)) → ℝ :=
  Fin.snoc (fun r ↦ -2 * Real.log (a r)) 0

/-- Their values on the horizontal coordinates. -/
@[simp]
theorem jetWeights_castSucc (a : Fin (k + n) → ℝ) (r : Fin (k + n)) :
    jetWeights a r.castSucc = -2 * Real.log (a r) :=
  Fin.snoc_castSucc ..

/-- Their value on the last coordinate. -/
@[simp]
theorem jetWeights_last (a : Fin (k + n) → ℝ) : jetWeights a (Fin.last (k + n)) = 0 :=
  Fin.snoc_last ..

/-- Their exponentials of halves undo the factors. -/
theorem exp_jetWeights {a : Fin (k + n) → ℝ} {r : Fin (k + n)} (ha : 0 < a r) :
    Real.exp (jetWeights a r.castSucc / 2) = (a r)⁻¹ := by
  rw [jetWeights_castSucc, show -2 * Real.log (a r) / 2 = -Real.log (a r) by ring, Real.exp_neg,
    Real.exp_log ha]

/-- They move continuously. -/
theorem continuous_jetWeights {X : Type*} [TopologicalSpace X] {a : X → Fin (k + n) → ℝ}
    (ha : Continuous a) (hpos : ∀ x r, 0 < a x r) : Continuous fun x ↦ jetWeights (a x) :=
  continuous_pi fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact continuous_const.congr fun x ↦ (jetWeights_last (a x)).symm
    | cast r =>
      exact (continuous_const.mul (((continuous_apply r).comp ha).log fun x ↦
        (hpos x r).ne')).congr fun x ↦ (jetWeights_castSucc (a x) r).symm

/-- The rows of the scaled plane after a matrix are those of the frame. -/
theorem scaledMeetRows_jetTangent (hj : j ≤ n) (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    {q : JetData k n} (hq : ∀ r, 0 < q.2.1 r) :
    scaledMeetRows hj G (jetWeights q.2.1) (jetTangent q).toLinearMap.toMatrix' =
      jetRows hj G q.1 := by
  rw [scaledMeetRows, jetRows]
  congr 2
  ext r b
  rw [diagonal_mul, exp_jetWeights (hq r), submatrix_apply, LinearMap.toMatrix'_apply,
    LinearMap.toMatrix'_apply]
  simp [jetTangent_castSucc, (hq r).ne']

variable (hj : j ≤ n) (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ) [Finite ι]

/-- **Rows chosen continuously in the matched data.** -/
def meetRows : C(matchedData hj g, Matrix (Fin j) (Fin (n + 1)) ℝ) :=
  (exists_continuous_rows hj g).choose

/-- They are matched with every slope. -/
theorem isMatchedForm_meetRows (q : matchedData hj g) (i : ι) :
    IsMatchedForm (jetRows hj (g i) q.1.1) (meetRows hj g q) (formMatrixOf q.1.2.2) :=
  (exists_continuous_rows hj g).choose_spec q i

variable [Nonempty ι]

/-- **The mark of a jet**, over coordinates of its plane. -/
def jetMark (q : matchedData hj g) (P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ) : Mark k n :=
  targetMark (jetTangent q.1).toLinearMap.toMatrix' P
    (isMatchedForm_meetRows hj g q (Classical.arbitrary ι)) (jetWeights q.1.2.1)

/-- Its weights. -/
theorem jetMark_weights (q : matchedData hj g)
    (P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ) :
    (jetMark hj g q P).2.2 = jetWeights q.1.2.1 :=
  rfl

/-- **It is matched in the meet.** -/
theorem isMeetMark_jetMark (q : matchedData hj g)
    {P : Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ}
    (hP : P * (jetTangent q.1).toLinearMap.toMatrix' = 1) :
    IsMeetMark hj g (meetRows hj g q) (formMatrixOf q.1.2.2)
      (jetTangent q.1).toLinearMap.toMatrix' (jetMark hj g q P) := fun i ↦ by
  rw [jetMark_weights, scaledMeetRows_jetTangent hj (g i) q.2.1,
    show jetMark hj g q P = targetMark (jetTangent q.1).toLinearMap.toMatrix' P
        (isMatchedForm_meetRows hj g q i) (jetWeights q.1.2.1) from
      targetMark_congr rfl rfl rfl _ _ rfl]
  exact isMatchedMark_targetMark hj hP (isMatchedForm_meetRows hj g q i) _

/-- **The marks vary continuously.** -/
theorem continuous_jetMark {X : Type*} [TopologicalSpace X] {qx : X → matchedData hj g}
    {Px : X → Matrix (Fin (n + 1)) (Fin (k + (n + 1))) ℝ} (hq : Continuous qx)
    (hP : Continuous Px) : Continuous fun x ↦ jetMark hj g (qx x) (Px x) := by
  refine continuous_targetMark ((meetRows hj g).continuous.comp hq)
    ((continuous_formMatrixOf_jetRows (k := k) hj).1.comp
      (continuous_subtype_val.comp hq).snd.snd) ?_ hP
    (continuous_jetWeights (continuous_subtype_val.comp hq).snd.fst fun x ↦ (qx x).2.1) _
  exact continuous_pi fun a ↦ continuous_pi fun b ↦ by
    simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
    exact (continuous_apply a).comp
      ((continuous_jetTangent.comp (continuous_subtype_val.comp hq)).clm_apply continuous_const)

omit [Finite ι] [Nonempty ι] in
/-- Jets of the meet have matched data. -/
theorem IsMeetJet.mem_matchedData {hj : j ≤ n} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {q : JetData k n} (h : IsMeetJet hj g q) : q ∈ matchedData hj g :=
  ⟨h.pos, h.exists_matched⟩

end TangleGeneral.Higher

end
