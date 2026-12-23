import Canon.Manifold.Morse
import Canon.Published2.Stabilisation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Tests for the stabilisation of a function

Where the new variables vanish the stabilised function is the old one, and stabilising twice is
stabilising by all the new variables at once. Two new variables with different signs make a saddle.
The critical points of the stabilised function are those of the old one, and they are non-degenerate
exactly if they were so before.
-/

namespace Published2.Stabilisation.Sanity

open scoped Manifold ContDiff

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Where the new variables vanish the function has not changed. -/
theorem stabilise_zero {E : Type*} (ε : ι → ℤˣ) (g : E → ℝ) (x : E) :
    stabilise ε g (x, 0) = g x := by
  simp [stabilise]

/-- Stabilising twice is stabilising by all the new variables at once. -/
theorem stabilise_stabilise {E : Type*} (ε : ι → ℤˣ) (δ : κ → ℤˣ) (g : E → ℝ) (x : E) (y : ι → ℝ)
    (z : κ → ℝ) :
    stabilise δ (stabilise ε g) ((x, y), z) = stabilise (Sum.elim ε δ) g (x, Sum.elim y z) := by
  simp [stabilise, add_assoc]

/-- Two new variables with the signs `1` and `-1` make a saddle out of a constant. -/
theorem stabilise_saddle (y z : ℝ) :
    stabilise ![1, -1] (fun _ : Unit => 0) ((), ![y, z]) = y ^ 2 - z ^ 2 := by
  simp [stabilise, sub_eq_add_neg]

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}

/-- The stabilised function is differentiable where the old one is so. -/
theorem hasFDerivAt_stabilise (ε : ι → ℤˣ) (x : E × (ι → ℝ)) (h : DifferentiableAt ℝ g x.1) :
    HasFDerivAt (stabilise ε g) ((fderiv ℝ g x.1).comp (.fst ℝ E (ι → ℝ)) +
      ∑ i, ((ε i : ℤ) * (2 * x.2 i)) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp
        (.snd ℝ E (ι → ℝ))) x := by
  refine (h.hasFDerivAt.comp x hasFDerivAt_fst).add (HasFDerivAt.fun_sum fun i _ => ?_)
  have h₁ : HasFDerivAt (fun x : E × (ι → ℝ) => x.2 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp (.snd ℝ E (ι → ℝ))) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
      (.snd ℝ E (ι → ℝ))).hasFDerivAt
  refine ((h₁.pow 2).const_mul ((ε i : ℤ) : ℝ)).congr_fderiv ?_
  simp [smul_smul]

/-- The derivative of the stabilised function, at a vector. -/
theorem fderiv_stabilise (ε : ι → ℤˣ) (x v : E × (ι → ℝ)) (h : DifferentiableAt ℝ g x.1) :
    fderiv ℝ (stabilise ε g) x v = fderiv ℝ g x.1 v.1 + ∑ i, (ε i : ℤ) * (2 * x.2 i * v.2 i) := by
  rw [(hasFDerivAt_stabilise ε x h).fderiv]
  simp [mul_assoc]

/-- The critical points of the stabilised function are those of the old one. -/
theorem fderiv_stabilise_eq_zero_iff (ε : ι → ℤˣ) (x : E × (ι → ℝ)) (h : DifferentiableAt ℝ g x.1) :
    fderiv ℝ (stabilise ε g) x = 0 ↔ fderiv ℝ g x.1 = 0 ∧ x.2 = 0 := by
  classical
  constructor
  · intro h₀
    refine ⟨ContinuousLinearMap.ext fun v => ?_, funext fun i => ?_⟩
    · have := fderiv_stabilise ε x (v, 0) h
      rw [h₀] at this
      simpa using this.symm
    · have := fderiv_stabilise ε x (0, Pi.single i 1) h
      rw [h₀] at this
      simpa [Pi.single_apply] using this.symm
  · rintro ⟨h₁, h₂⟩
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_stabilise ε x v h, h₁, h₂]
    simp

/-- The second derivative of the stabilised function. -/
theorem fderiv_fderiv_stabilise (ε : ι → ℤˣ) (hg : ContDiff ℝ 2 g) (x u v : E × (ι → ℝ)) :
    fderiv ℝ (fderiv ℝ (stabilise ε g)) x u v =
      fderiv ℝ (fderiv ℝ g) x.1 u.1 v.1 + ∑ i, (ε i : ℤ) * (2 * u.2 i * v.2 i) := by
  have hd : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hd' : Differentiable ℝ (fderiv ℝ g) := (hg.fderiv_right le_rfl).differentiable one_ne_zero
  have hs : ContDiff ℝ 2 (stabilise ε g) := by
    unfold stabilise
    fun_prop
  have hs' : Differentiable ℝ (fderiv ℝ (stabilise ε g)) :=
    (hs.fderiv_right le_rfl).differentiable one_ne_zero
  have h₁ : fderiv ℝ (fun y => fderiv ℝ (stabilise ε g) y v) x u =
      fderiv ℝ (fderiv ℝ (stabilise ε g)) x u v := by
    rw [((hs' x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
    simp
  have h₂ (i : ι) : HasFDerivAt (fun y : E × (ι → ℝ) => (ε i : ℤ) * (2 * y.2 i * v.2 i))
      (((ε i : ℤ) * (2 * v.2 i) : ℝ) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (.snd ℝ E (ι → ℝ))) x := by
    refine (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
      (.snd ℝ E (ι → ℝ))).hasFDerivAt.const_mul
        (((ε i : ℤ) : ℝ) * (2 * v.2 i))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply]
    ring
  have h₃ : HasFDerivAt (fun y : E × (ι → ℝ) => fderiv ℝ g y.1 v.1)
      (((fderiv ℝ (fderiv ℝ g) x.1).flip v.1).comp (.fst ℝ E (ι → ℝ))) x := by
    refine (((hd' x.1).hasFDerivAt.comp x hasFDerivAt_fst).clm_apply
      (hasFDerivAt_const v.1 x)).congr_fderiv ?_
    ext <;> simp
  rw [← h₁, funext fun y => fderiv_stabilise ε y v (hd y.1),
    (h₃.fun_add (HasFDerivAt.fun_sum fun i _ => h₂ i)).fderiv]
  simp [mul_assoc, mul_comm (u.2 _)]

/-- On a vector space the Hessian is the second derivative. -/
theorem chartHessian_eq (f : E → ℝ) (x : E) :
    Manifold.chartHessianB 𝓘(ℝ, E) f x = fderiv ℝ (fderiv ℝ f) x := by
  simp only [Manifold.chartHessianB, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
    Set.range_id, fderivWithin_univ, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, id]

/-- A critical point of the stabilised function is non-degenerate exactly if it was so before. -/
theorem isNondegenerateCriticalPoint_stabilise [FiniteDimensional ℝ E] (ε : ι → ℤˣ)
    (hg : ContDiff ℝ 2 g) (x : E) :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, E × (ι → ℝ)) (stabilise ε g) (x, 0) ↔
      Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, E) g x := by
  classical
  have hd : Differentiable ℝ g := hg.differentiable two_ne_zero
  have hs : DifferentiableAt ℝ (stabilise ε g) (x, 0) :=
    (hasFDerivAt_stabilise ε (x, 0) (hd x)).differentiableAt
  rw [Manifold.IsNondegenerateCriticalPointB, Manifold.IsNondegenerateCriticalPointB,
    Manifold.IsCriticalPoint, Manifold.IsCriticalPoint, chartHessian_eq, chartHessian_eq]
  refine and_congr (iff_of_true BoundarylessManifold.isInteriorPoint
    BoundarylessManifold.isInteriorPoint) (and_congr ?_ ?_)
  · rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, mdifferentiableAt_iff_differentiableAt,
      mdifferentiableAt_iff_differentiableAt]
    refine and_congr (iff_of_true hs (hd x)) ?_
    exact (fderiv_stabilise_eq_zero_iff ε (x, 0) (hd x)).trans (and_iff_left rfl)
  · simp only [fderiv_fderiv_stabilise ε hg]
    constructor
    · intro h u hu
      obtain ⟨v, hv⟩ := h (u, 0) fun e => hu (congrArg Prod.fst e)
      exact ⟨v.1, by simpa using hv⟩
    · intro h u hu
      by_cases hu₁ : u.1 = 0
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : u.2 = 0 => hu (Prod.ext hu₁ e)
        refine ⟨(0, Pi.single i 1), ?_⟩
        simpa [hu₁, Pi.single_apply] using hi
      · obtain ⟨v, hv⟩ := h u.1 hu₁
        exact ⟨(v, 0), by simpa using hv⟩

end Calculus

end Published2.Stabilisation.Sanity
