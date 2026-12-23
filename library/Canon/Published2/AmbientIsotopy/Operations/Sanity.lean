/-
Tests for the operations on ambient isotopies.
-/
import Canon.Lemmas.Links2.AmbientIsotopy.Examples
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Published2.AmbientIsotopy.Operations

/-!
# Tests for the operations on ambient isotopies

* Composites in the two orders, inverses and changes of time of the translations `x ↦ x + t` and of
  the scalings `x ↦ exp t * x` of the line are computed.
* The stages of the constant isotopy, the inverse, the composite and the change of time.
* The supports of the constant isotopy, of the inverse and of a composite.
-/

namespace Published2.AmbientIsotopyOperationsSanity

open AmbientIsotopyExamples
open scoped Manifold ContDiff

/-! ### Examples on the line -/

/-- Value: the translations move `x` to `x + t`. -/
theorem translation_stage (t x : ℝ) : translation.stage t x = x + t := rfl

/-- Value: the scalings move `x` to `exp t * x`. -/
theorem scaling_stage (t x : ℝ) : scaling.stage t x = Real.exp t * x := rfl

/-- Value: translating by `t` and then scaling by `exp t` moves `x` to `exp t * (x + t)`. -/
theorem translation_trans_scaling (t x : ℝ) :
    (translation.trans scaling).stage t x = Real.exp t * (x + t) := rfl

/-- Value: in the other order the point `x` moves to `exp t * x + t`. -/
theorem scaling_trans_translation (t x : ℝ) :
    (scaling.trans translation).stage t x = Real.exp t * x + t := rfl

/-- Value: the inverse of the translations moves `x` to `x - t`. -/
theorem translation_symm (t x : ℝ) : translation.symm.stage t x = x - t := rfl

/-- Value: with the change of time `t ↦ t ^ 2` the translations move `0` to `4` at the time `2`. -/
theorem translation_reparam :
    (translation.reparam (fun t => t ^ 2) (contDiff_id.pow 2) (by simp)).stage 2 0 = 4 := by
  change (0 : ℝ) + 2 ^ 2 = 4
  norm_num

/-! ### The stages -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Property: the constant isotopy never moves a point. -/
theorem refl_stage (t : ℝ) (x : M) : (AmbientIsotopy.refl I M).stage t x = x := rfl

/-- Property: the stages of the inverse isotopy undo the stages. -/
theorem symm_stage_stage (F : AmbientIsotopy I M) (t : ℝ) (x : M) :
    F.symm.stage t (F.stage t x) = x :=
  (F.stage t).symm_apply_apply x

/-- Property: the stages of a composite are the composites of the stages. -/
theorem trans_stage (F G : AmbientIsotopy I M) (t : ℝ) (x : M) :
    (F.trans G).stage t x = G.stage t (F.stage t x) := by
  change (G.track (F.track (t, x))).2 = _
  rw [F.track_apply]
  rfl

/-- Property: an isotopy followed by its inverse is constant. -/
theorem trans_symm (F : AmbientIsotopy I M) : F.trans F.symm = AmbientIsotopy.refl I M :=
  AmbientIsotopy.ext_stage fun t x => by
    rw [trans_stage, symm_stage_stage, refl_stage]

/-- Property: a change of time evaluates the isotopy at the new time. -/
theorem reparam_stage (F : AmbientIsotopy I M) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (h0 : θ 0 = 0)
    (t : ℝ) (x : M) : (F.reparam θ hθ h0).stage t x = F.stage (θ t) x := rfl

/-! ### The support -/

/-- Value: the constant isotopy has empty support. -/
theorem support_refl : (AmbientIsotopy.refl I M).support = ∅ := by
  simp [AmbientIsotopy.support, refl_stage]

/-- Property: an isotopy and its inverse have the same support. -/
theorem support_symm (F : AmbientIsotopy I M) : F.symm.support = F.support := by
  have h : ∀ t x, F.symm.stage t x ≠ x ↔ F.stage t x ≠ x := fun t x => by
    rw [not_iff_not]
    exact ⟨fun h => by conv_lhs => rw [← h]; exact (F.stage t).apply_symm_apply x,
      fun h => by conv_lhs => rw [← h]; exact symm_stage_stage F t x⟩
  simp only [AmbientIsotopy.support, h]

/-- Property: the support of a composite lies in the union of the supports. -/
theorem support_trans_subset (F G : AmbientIsotopy I M) :
    (F.trans G).support ⊆ F.support ∪ G.support := by
  refine closure_minimal ?_ (F.isClosed_support.union G.isClosed_support)
  rintro x ⟨t, ht⟩
  by_contra hx
  rw [Set.mem_union, not_or] at hx
  exact ht (by rw [trans_stage, F.stage_eq_self hx.1, G.stage_eq_self hx.2])

end Published2.AmbientIsotopyOperationsSanity
