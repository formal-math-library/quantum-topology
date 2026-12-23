/-
The Hilbert space of square-integrable differential forms on a closed Riemannian manifold.
-/
import Canon.Lemmas.Links.Riemannian.FormInner
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Canon.Lemmas.Manifold.DifferentialOperator.VolumePositive
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Square-integrable differential forms

Let `(M, g)` be a closed Riemannian manifold. The inner products of its tangent spaces extend to
alternating forms, and the integral of the inner product of two smooth differential forms of
degree `k` is an inner product on the space of these forms. The completion is the Hilbert space
`L²Ω^k(M)` on which Hodge theory takes place. Forms have real or complex values.

* `Published.Riemannian.formInner g α β x`: the inner product of two forms at a point.
* `Published.Riemannian.SmoothForm g 𝕜 k`: the smooth forms with their `L²` inner product.
* `Published.Riemannian.SquareIntegrableForm g 𝕜 k`: the Hilbert space `L²Ω^k(M)`.
-/

open Bundle MeasureTheory Module
open scoped Manifold ContDiff InnerProductSpace ComplexConjugate

noncomputable section

namespace Published.Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  (𝕜 : Type*) [RCLike 𝕜]

section Pointwise

variable {𝕜} {k : ℕ}

/-- The inner product at `x` of two differential forms `α` and `β` of degree `k`. For an
orthonormal basis `e` of the tangent space at `x` it is the sum over `i₁ < … < iₖ` of the inner
products of `α (e_{i₁}, …, e_{iₖ})` and `β (e_{i₁}, …, e_{iₖ})`, which is the sum over all
`k`-tuples of indices divided by `k!`. -/
def formInner (α β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] 𝕜) (x : M) : 𝕜 :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → Fin (finrank ℝ (TangentSpace (𝓡 n) x)),
    ⟪α x (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x) ∘ f),
      β x (stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x) ∘ f)⟫_𝕜

variable {g} {α β : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] 𝕜}

/-- The inner product of two smooth forms is a continuous function. -/
theorem continuous_formInner (hα : Manifold.IsSmoothForm (𝓡 n) α)
    (hβ : Manifold.IsSmoothForm (𝓡 n) β) : Continuous (formInner g α β) :=
  continuous_const.smul <| Links.continuous_sum_inner_comp g hα hβ _ fun _ => ⟨_, rfl⟩

/-- The inner product of forms is Hermitian. -/
theorem conj_formInner (x : M) : conj (formInner g β α x) = formInner g α β x := by
  simp only [formInner, RCLike.conj_smul, map_sum, inner_conj_symm]

/-- The inner product of forms is additive in the first form. -/
theorem formInner_add_left (γ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] 𝕜) (x : M) :
    formInner g (α + γ) β x = formInner g α β x + formInner g γ β x := by
  simp only [formInner, Pi.add_apply, ContinuousAlternatingMap.add_apply, inner_add_left,
    Finset.sum_add_distrib, smul_add]

/-- The inner product of forms is conjugate linear in the first form. -/
theorem formInner_smul_left (c : 𝕜) (x : M) :
    formInner g (c • α) β x = conj c * formInner g α β x := by
  simp only [formInner, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, inner_smul_left,
    ← Finset.mul_sum, mul_smul_comm]

/-- The inner product of a form with itself is not negative. -/
theorem re_formInner_self_nonneg (x : M) : 0 ≤ RCLike.re (formInner g α α x) := by
  simp only [formInner, RCLike.smul_re, map_sum]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ => inner_self_nonneg)

/-- A form vanishes at a point if its inner product with itself does. -/
theorem eq_zero_of_re_formInner_self {x : M} (h : RCLike.re (formInner g α α x) = 0) :
    α x = 0 := by
  simp only [formInner, RCLike.smul_re, map_sum] at h
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have _ : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => inner_self_nonneg).1
    ((mul_eq_zero.1 h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.2 k.factorial_ne_zero)))
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) x)).toBasis.ext_alternating fun v _ => ?_)
  simpa [Function.comp_def, inner_self_eq_norm_sq] using h0 v (Finset.mem_univ v)

end Pointwise

variable (k : ℕ)

/-- The vector space of the smooth differential forms of degree `k` on `M` with values in `𝕜`. -/
def smoothForms : Submodule 𝕜 ((x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] 𝕜) where
  carrier := {η | Manifold.IsSmoothForm (𝓡 n) η}
  add_mem' h h' := h.add h'
  zero_mem' := Manifold.isSmoothForm_zero
  smul_mem' c _ h x := (h x).const_smul c

/-- The smooth forms of degree `k` with values in `𝕜`, as the vector space which the metric `g`
makes an inner product space. -/
def SmoothForm (_g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) : Type _ :=
  smoothForms (n := n) (M := M) 𝕜 k

instance : AddCommGroup (SmoothForm g 𝕜 k) :=
  inferInstanceAs (AddCommGroup (smoothForms (n := n) (M := M) 𝕜 k))

instance : Module 𝕜 (SmoothForm g 𝕜 k) :=
  inferInstanceAs (Module 𝕜 (smoothForms (n := n) (M := M) 𝕜 k))

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

variable {𝕜 k g} in
/-- The inner product of two smooth forms is integrable. -/
theorem integrable_formInner (α β : smoothForms (n := n) (M := M) 𝕜 k) :
    Integrable (formInner g α.1 β.1) (Riemannian.volumeMeasure g) :=
  haveI := Riemannian.volumeMeasure_isFiniteMeasure g
  (continuous_formInner α.2 β.2).integrable_of_hasCompactSupport (.of_compactSpace _)

variable {𝕜 k g} in
/-- A smooth form is zero if the integral of its squared length is. -/
theorem eq_zero_of_integral_formInner (α : smoothForms (n := n) (M := M) 𝕜 k)
    (h : ∫ x, formInner g α.1 α.1 x ∂(Riemannian.volumeMeasure g) = 0) : α = 0 := by
  have _ := Riemannian.volumeMeasure_isOpenPosMeasure g
  have h0 : ∫ x, RCLike.re (formInner g α.1 α.1 x) ∂(Riemannian.volumeMeasure g) = 0 := by
    rw [integral_re (integrable_formInner α α), h, map_zero]
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => re_formInner_self_nonneg x)
    (integrable_formInner α α).re).1 h0
  have h2 := (RCLike.continuous_re.comp (continuous_formInner α.2 α.2)).ae_eq_iff_eq
    (Riemannian.volumeMeasure g) continuous_zero |>.1 h1
  exact Subtype.ext (funext fun x => eq_zero_of_re_formInner_self (congrFun h2 x))

/-- The `L²` inner product of smooth forms: the integral of their inner product over `M`. -/
@[instance_reducible]
def smoothFormCore : InnerProductSpace.Core 𝕜 (SmoothForm g 𝕜 k) where
  inner α β := ∫ x, formInner g α.1 β.1 x ∂(Riemannian.volumeMeasure g)
  conj_inner_symm α β := by
    rw [← integral_conj]
    exact integral_congr_ae (.of_forall fun x => conj_formInner x)
  re_inner_nonneg α := by
    rw [← integral_re (integrable_formInner α α)]
    exact integral_nonneg fun x => re_formInner_self_nonneg x
  add_left α β γ := by
    refine (integral_congr_ae (.of_forall fun x => formInner_add_left β.1 x)).trans ?_
    exact integral_add (integrable_formInner α γ) (integrable_formInner β γ)
  smul_left α β c := by
    refine (integral_congr_ae (.of_forall fun x => formInner_smul_left c x)).trans ?_
    exact integral_const_mul _ _
  definite α h := eq_zero_of_integral_formInner α h

instance : NormedAddCommGroup (SmoothForm g 𝕜 k) := (smoothFormCore g 𝕜 k).toNormedAddCommGroup

instance : InnerProductSpace 𝕜 (SmoothForm g 𝕜 k) := .ofCore (smoothFormCore g 𝕜 k).toCore

/-- The Hilbert space `L²Ω^k(M)` of the square-integrable differential forms of degree `k` on the
closed Riemannian manifold `(M, g)`, with values in `𝕜`: the completion of the space of smooth
forms in the inner product `∫ ⟨α, β⟩` for the Riemannian measure.

See more: standard textbooks
Original citation: Warner, Foundations of Differentiable Manifolds and Lie Groups.
See more: Carron, L² harmonics forms on non compact manifolds, arXiv:0704.3194, §1.1.3.a; Eynard,
Lectures on compact Riemann surfaces, arXiv:1805.06405
Convention: `𝕜` is `ℝ` or `ℂ`, and the inner product is conjugate linear in the first form; forms of degree `k` are normed so that the `e^{i₁} ∧ … ∧ e^{iₖ}` with `i₁ < … < iₖ` are orthonormal for an orthonormal coframe `e`; no orientation is needed. -/
abbrev SquareIntegrableForm : Type _ := UniformSpace.Completion (SmoothForm g 𝕜 k)

end Published.Riemannian
