/-
Tests for ambient isotopies.
-/
import Canon.Knot.SmoothAmbient
import Canon.Lemmas.Links2.AmbientIsotopy.Examples
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.Links3.Analysis.MulAbs
import Canon.Published2.AmbientIsotopy.Basic

/-!
# Tests for `Published2.AmbientIsotopy`

* The translations `x ↦ x + t` and the scalings `x ↦ exp t * x` are ambient isotopies of the line.
* No ambient isotopy of the line ends at `x ↦ -x`: all stages are increasing.
* The translations by `1 + t` do not start at the identity, and the translations by `t * |t|` depend
  on the time only once continuously differentiably; neither are the stages of an ambient isotopy.
* A smooth family of diffeomorphisms of a manifold without boundary that starts at the identity is
  an ambient isotopy, and exactly one.
* `Knot.SmoothAmbientIsotopic` is the relation of being carried onto each other by the stage at
  time `1` of an ambient isotopy.
* The support is closed and contains all points that move.  The support of the scalings contains the
  fixed point `0`.
-/

namespace Published2.AmbientIsotopySanity

open AmbientIsotopyExamples
open scoped Manifold ContDiff

/-! ### Examples on the line -/

/-- Value: the translations move `x` to `x + t`. -/
theorem translation_stage (t x : ℝ) : translation.stage t x = x + t := rfl

/-- Value: an ambient isotopy of the line whose track moves `(t, x)` to `(t, x + t)` consists of the
translations to the right: at the time `2` the point `3` has come to `5`. -/
theorem stage_two_three (F : AmbientIsotopy 𝓘(ℝ, ℝ) ℝ) (hF : ∀ t x, F.track (t, x) = (t, x + t)) :
    F.stage 2 3 = 5 :=
  (congrArg Prod.snd (hF 2 3)).trans (by norm_num)

/-- Value: the scalings move `x` to `exp t * x`. -/
theorem scaling_stage (t x : ℝ) : scaling.stage t x = Real.exp t * x := rfl

/-- Non-example: no ambient isotopy of the line ends at the reflection `x ↦ -x`.  The stages are
injective and start at the identity, so the image of `1` stays above the image of `0`. -/
theorem stage_one_ne_neg (F : AmbientIsotopy 𝓘(ℝ, ℝ) ℝ) : ⇑(F.stage 1) ≠ fun x => -x := by
  intro h
  have hc : ∀ x : ℝ, Continuous fun t : ℝ => F.stage t x := fun x =>
    F.contMDiff_stage.continuous.comp (Continuous.prodMk continuous_id continuous_const)
  have h0 : F.stage 0 1 - F.stage 0 0 = 1 := by
    rw [F.stage_zero]
    exact sub_zero 1
  have h1 : F.stage 1 1 - F.stage 1 0 = -1 := by
    rw [h]
    norm_num
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
    ((hc 1).sub (hc 0)).continuousOn
    (show (0 : ℝ) ∈ Set.uIcc (F.stage 0 1 - F.stage 0 0) (F.stage 1 1 - F.stage 1 0) by
      rw [h0, h1]
      norm_num [Set.mem_uIcc])
  exact one_ne_zero ((F.stage t).injective (sub_eq_zero.1 ht))

/-- Non-example: the translations of the line by `1 + t` are a smooth family of diffeomorphisms, but
the first of them is not the identity. -/
theorem not_exists_stage_eq_add_one_add :
    ¬ ∃ F : AmbientIsotopy 𝓘(ℝ, ℝ) ℝ, ∀ t x, F.stage t x = x + (1 + t) := by
  rintro ⟨F, h⟩
  have h0 : F.stage 0 0 = 0 := by rw [F.stage_zero]; rfl
  rw [h] at h0
  norm_num at h0

/-- Non-example: the translations of the line by `t * |t|` are diffeomorphisms, the first of them
is the identity, and they depend on the time once continuously differentiably, but not smoothly. -/
theorem not_exists_stage_eq_add_mul_abs :
    ¬ ∃ F : AmbientIsotopy 𝓘(ℝ, ℝ) ℝ, ∀ t x, F.stage t x = x + t * |t| := by
  rintro ⟨F, h⟩
  have h0 : ContDiff ℝ (⊤ : ℕ∞) fun t => F.stage t 0 :=
    (F.contMDiff_stage.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  simp only [h, zero_add] at h0
  exact Published3.not_contDiff_mul_abs h0

/-! ### The stages -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Property: at time `0` an ambient isotopy is the identity. -/
theorem stage_zero (F : AmbientIsotopy I M) (x : M) : F.stage 0 x = x :=
  congrArg Prod.snd (F.track_zero x)

/-- Property: every point moves along a smooth path that starts at the point. -/
theorem contMDiff_path (F : AmbientIsotopy I M) (x : M) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t => F.stage t x) ∧ F.stage 0 x = x :=
  ⟨F.contMDiff_stage.comp (contMDiff_id.prodMk contMDiff_const), stage_zero F x⟩

/-- Every smooth family of diffeomorphisms of a finite-dimensional manifold without boundary that
starts at the identity is the family of the stages of exactly one ambient isotopy. -/
theorem existsUnique_stage_eq [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    (ψ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => ψ p.1 p.2)
    (h0 : ψ 0 = Diffeomorph.refl I M ∞) :
    ∃! F : AmbientIsotopy I M, ∀ t, F.stage t = ψ t := by
  obtain ⟨F, hF⟩ := AmbientIsotopy.exists_stage_eq ψ hψ fun x => by rw [h0]; rfl
  exact ⟨F, hF, fun G hG => AmbientIsotopy.ext_stage fun t x => by rw [hG, hF]⟩

/-- Link with `Knot.SmoothAmbientIsotopic`: two maps into a finite-dimensional Hausdorff manifold
without boundary are smoothly ambient isotopic exactly when the stage at time `1` of an ambient
isotopy carries the first to the second. -/
theorem smoothAmbientIsotopic_iff [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] {X : Type*} (f g : X → M) :
    Knot.SmoothAmbientIsotopic I f g ↔ ∃ F : AmbientIsotopy I M, F.stage 1 ∘ f = g := by
  constructor
  · rintro ⟨-, -, ψ, hψ, h0, h1⟩
    obtain ⟨F, hF, -⟩ := existsUnique_stage_eq ψ hψ h0
    exact ⟨F, by rw [hF, h1]⟩
  · rintro ⟨F, hF⟩
    exact ⟨inferInstance, inferInstance, F.stage, F.contMDiff_stage, F.stage_zero, hF⟩

/-! ### The support -/

/-- Property: the support is closed. -/
theorem isClosed_support (F : AmbientIsotopy I M) : IsClosed F.support := isClosed_closure

/-- Property: the support is the smallest closed set that contains all points that move. -/
theorem support_subset_iff (F : AmbientIsotopy I M) {C : Set M} (hC : IsClosed C) :
    F.support ⊆ C ↔ ∀ x ∉ C, ∀ t, F.stage t x = x := by
  constructor
  · exact fun h x hx => F.stage_eq_self fun hx' => hx (h hx')
  · intro h
    refine closure_minimal (fun x ⟨t, ht⟩ => ?_) hC
    by_contra hx
    exact ht (h x hx t)

/-- Value: the support of the scalings is the whole line, although they fix the point `0`. -/
theorem support_scaling : scaling.support = Set.univ ∧ ∀ t, scaling.stage t 0 = 0 := by
  refine ⟨?_, fun t => by rw [scaling_stage, mul_zero]⟩
  have h : {x : ℝ | x ≠ 0} ⊆ {x | ∃ t, scaling.stage t x ≠ x} := fun x hx =>
    ⟨1, fun h => by
      rw [scaling_stage] at h
      have h2 : Real.exp 1 = 1 := mul_right_cancel₀ hx (h.trans (one_mul x).symm)
      exact one_ne_zero (Real.exp_eq_one_iff 1 |>.1 h2)⟩
  exact (dense_compl_singleton (0 : ℝ)).mono h |>.closure_eq

end Published2.AmbientIsotopySanity
