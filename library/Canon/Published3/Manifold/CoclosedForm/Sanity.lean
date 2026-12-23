/-
Tests for the co-closed differential forms.
-/
import Canon.Lemmas.Links2.HodgeTheory.ClosedManifold
import Canon.Lemmas.Links2.HodgeTheory.Euclidean
import Canon.Published3.Manifold.CoclosedForm
import Canon.Published3.Manifold.Codifferential.Sanity

/-!
# Tests for `Published3.IsCoclosedForm`

* A smooth form `η` is co-closed exactly if its star is closed, and on a closed manifold exactly if
  it is orthogonal to the derivatives of all smooth forms.
* The codifferentials of smooth forms are co-closed, and on a closed manifold the harmonic forms are
  the ones that are closed and co-closed.
* A smooth one-form on Euclidean three-space is co-closed exactly if its divergence vanishes:
  `x₁ dx₀` is co-closed and `x₀ dx₀` is not.
-/

namespace Published3.CoclosedFormSanity

open Manifold
open Published3.EuclideanStar (E3 e)
open scoped Manifold ContDiff

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (o : Manifold.Orientation (𝓡 n) M) [NeZero n] {k : ℕ}

/-- A form is co-closed exactly if it is smooth and its star is closed. -/
theorem isCoclosedForm_iff_hodgeStar (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    IsCoclosedForm g o η ↔
      IsSmoothForm (𝓡 n) η ∧ extDeriv (𝓡 n) (hodgeStar g o (n - k) η) = 0 := by
  match k with
  | 0 => exact (and_iff_left (eq_zero_of_lt (show n < n - 0 + 1 by omega) _)).symm
  | j + 1 =>
    refine and_congr_right fun _ => ?_
    rw [codifferential_eq_codiff]
    exact ⟨extDeriv_hodgeStar_eq_zero, fun h => by rw [codiff, h, map_zero, smul_zero]⟩

/-- The codifferentials of smooth forms are co-closed. -/
theorem isCoclosedForm_codifferential
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) :
    IsCoclosedForm g o (codifferential g o η) := by
  have hs : IsSmoothForm (𝓡 n) (codifferential g o η) := codifferential_eq_codiff g o η ▸ hη.codiff
  match k with
  | 0 => exact hs
  | _ + 1 => exact ⟨hs, codifferential_codifferential g o hη⟩

variable [T2Space M] [CompactSpace M]

/-- On a closed manifold a smooth form is co-closed exactly if it is orthogonal to the derivatives
of all smooth forms. -/
theorem isCoclosedForm_iff_formInner {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 n) η) : IsCoclosedForm g o η ↔
      ∀ α : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) α →
        formInner g o (extDeriv (𝓡 n) α) η = 0 := by
  constructor
  · intro h α hα
    rw [formInner_codifferential g o hα hη, h.2, formInner_comm hα isSmoothForm_zero,
      formInner_zero_left]
  · intro h
    have hs : IsSmoothForm (𝓡 n) (codifferential g o η) :=
      codifferential_eq_codiff g o η ▸ hη.codiff
    refine ⟨hη, eq_zero_of_formInner_self (g := g) (o := o) hs ?_⟩
    rw [← formInner_codifferential g o hs hη, h _ hs]

/-- On a closed manifold the harmonic forms are the closed and co-closed ones. -/
theorem isHarmonic_iff (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    Published2.HodgeTheory.IsHarmonic g o η ↔ extDeriv (𝓡 n) η = 0 ∧ IsCoclosedForm g o η := by
  rw [Published2.HodgeTheory.isHarmonic_iff_mem_harmonicForms, isCoclosedForm_iff_hodgeStar]
  exact and_left_comm

end General

/-! ### Euclidean space -/

/-- A smooth one-form on Euclidean three-space is co-closed exactly if its divergence vanishes. -/
theorem isCoclosedForm_one_form_iff {η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 3) η) :
    IsCoclosedForm (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3) η ↔
      ∀ x, ∑ i, fderiv ℝ (fun y => η y ![e i]) x (e i) = 0 := by
  refine (and_iff_right hη).trans ⟨fun h x => neg_eq_zero.1 ?_, fun h => funext fun x =>
    ContinuousAlternatingMap.ext fun v => ?_⟩
  · rw [← codifferential_one_form hη, h]
    rfl
  · rw [Subsingleton.elim v ![]]
    exact (codifferential_one_form hη x).trans (neg_eq_zero.2 (h x))

/-- The one-form `f dx₀` on Euclidean three-space is co-closed exactly if the function `f` is smooth
with `∂₀ f = 0`. -/
theorem isCoclosedForm_smul_iff (f : E3 → ℝ) :
    IsCoclosedForm (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3)
        (fun x : E3 => ContinuousAlternatingMap.ofSubsingleton ℝ E3 ℝ (0 : Fin 1)
          (f x • EuclideanSpace.proj 0)) ↔
      ContDiff ℝ ∞ f ∧ ∀ x, fderiv ℝ f x (e 0) = 0 := by
  set η : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ := fun x : E3 =>
    ContinuousAlternatingMap.ofSubsingleton ℝ E3 ℝ (0 : Fin 1) (f x • EuclideanSpace.proj 0)
  have hη (x : E3) (i : Fin 3) : η x ![e i] = if i = 0 then f x else 0 := by
    change f x * e i 0 = _
    simp [eq_comm]
  have hs : IsSmoothForm (𝓡 3) η ↔ ContDiff ℝ ∞ f := by
    refine (isSmoothForm_self_iff (E := E3) (V := ℝ) (k := 1) _).trans ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun x => f x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
        (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E3) (F := ℝ)
          (0 : Fin 1)).symm.contDiff.comp h
      simpa using h1.clm_apply (contDiff_const (c := e 0))
    · exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E3) (F := ℝ)
        (0 : Fin 1)).contDiff.comp (h.smul contDiff_const)
  have h (hf : IsSmoothForm (𝓡 3) η) := isCoclosedForm_one_form_iff hf
  simp only [hη, Fin.sum_univ_three] at h
  simp at h
  exact ⟨fun h0 => ⟨hs.1 h0.1, (h h0.1).1 h0⟩, fun h0 => (h (hs.2 h0.1)).2 h0.2⟩

/-- Examples: `x₀ dx₁` and `x₀ dx₂` are co-closed, and `x₀ dx₀` is not. -/
theorem isCoclosedForm_coordForm_iff (l : Fin 3) :
    IsCoclosedForm (Riemannian.flatMetric E3) (Manifold.Orientation.euclidean 3)
      (EuclideanStar.coordForm l) ↔ l ≠ 0 := by
  refine (isCoclosedForm_one_form_iff (EuclideanStar.isSmoothForm_coordForm l)).trans ?_
  have h (x : E3) (i : Fin 3) :
      fderiv ℝ (fun y => EuclideanStar.coordForm l y ![e i]) x (e i) =
        if i = l then e i 0 else 0 := by
    simp only [EuclideanStar.coordForm_apply]
    split_ifs
    · exact EuclideanStar.fderiv_coord x _
    · simp
  simp [h, eq_comm]

end Published3.CoclosedFormSanity
