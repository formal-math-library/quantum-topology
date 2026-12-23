/-
Tests of the homotopy operator on the forms of a product with the line.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.LinePrimitive
import Canon.Published3.Manifold.LineHomotopy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the integration in the direction of time

The operator is a primitive of the closed forms that vanish at the time `a`, and on the derivative
of a function it gives the increase of the function.
-/

namespace Published3

namespace LineHomotopyTests

open Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {q : ℕ} {a : ℝ}

/-- The value on vectors is the integral of the values with the unit vector of time in front. -/
theorem lineHomotopy_apply
    {η : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ} {x : M}
    (hη : Continuous fun s : ℝ => (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from η (x, s))) (t : ℝ)
    (v : Fin q → E × ℝ) : lineHomotopy I a η (x, t) v =
      ∫ s in a..t, η (x, s) (Fin.cons (0, 1) v : Fin (q + 1) → E × ℝ) := by
  have h : Continuous fun s : ℝ =>
      (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from η (x, s)).curryLeft (0, 1) :=
    ((ContinuousLinearMap.apply ℝ _ ((0, 1) : E × ℝ)).continuous.comp
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E × ℝ) (F := ℝ)
        (n := q)).continuous).comp hη
  exact ((ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ v).intervalIntegral_comp_comm
    (h.intervalIntegrable a t)).symm

/-- On the plane, with the second coordinate as time `t` and the first as `x`, the operator makes
`(t² - a²) / 2 dx` from `t dt ∧ dx`. -/
theorem lineHomotopy_value {η : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ p v, η p v = p.2 * ((v 0).2 * (v 1).1 - (v 0).1 * (v 1).2)) (x t : ℝ)
    (v : Fin 1 → ℝ × ℝ) :
    lineHomotopy 𝓘(ℝ, ℝ) (M := ℝ) a η (x, t) v = (t ^ 2 - a ^ 2) / 2 * (v 0).1 := by
  have h : ∀ s, η (x, s) = s • η (0, 1) := fun s => by
    ext w
    simp [hη]
  refine (lineHomotopy_apply (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    ((continuous_id.smul continuous_const).congr fun s => (h s).symm) t v).trans ?_
  refine (intervalIntegral.integral_congr fun s _ => hη (x, s) _).trans ?_
  simp [integral_id]

variable [IsManifold I ∞ M] [I.Boundaryless]

/-- A smooth form is continuous along the lines. -/
theorem continuous_line {η : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (I.prod 𝓘(ℝ, ℝ)) η) (x : M) :
    Continuous fun s : ℝ => (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from η (x, s)) := by
  have hc := (Manifold.contDiffOn_formInChartB_cylinder (U := univ) (hη.isSmoothFormOn _)
    x).continuousOn.comp_continuous (f := fun s : ℝ => ((extChartAt I x x, s) : E × ℝ))
      (by fun_prop) fun s => ⟨⟨mem_extChartAt_target x, mem_univ _⟩, mem_univ s⟩
  exact hc.congr fun s => Manifold.formInChartB_cylinder_self η x 0 s

/-- On the derivative of a function the operator gives the increase of the function since the
time `a`. -/
theorem lineHomotopy_extDeriv {f : M × ℝ → ℝ} (hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (t : ℝ) : lineHomotopy I a (Manifold.extDeriv (I.prod 𝓘(ℝ, ℝ)) fun p =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) (Fin 0) (f p))
        (x, t) ![] = f (x, t) - f (x, a) := by
  have h := ((Manifold.isSmoothForm_constOfIsEmpty_iff f).2 hf).extDeriv
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ s, g s = Manifold.extDeriv (I.prod 𝓘(ℝ, ℝ)) (fun p =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) (Fin 0) (f p))
        (x, s) (Fin.cons (0, 1) ![] : Fin 1 → E × ℝ) := ⟨_, fun s => rfl⟩
  have hc : Continuous g := ((ContinuousAlternatingMap.apply ℝ (E × ℝ) ℝ
    (Fin.cons (0, 1) ![] : Fin 1 → E × ℝ)).continuous.comp (continuous_line h x)).congr
      fun s => (hg s).symm
  have hd : ∀ s : ℝ, HasDerivAt (fun s => f (x, s)) (g s) s := by
    intro s
    have hs := hf.mdifferentiable (by simp) (x, s)
    have h1 : HasFDerivAt (fun s => f (x, s)) (show ℝ →L[ℝ] ℝ from (show E × ℝ →L[ℝ] ℝ from
        mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) f (x, s)) ∘L ContinuousLinearMap.inr ℝ E ℝ) s :=
      (hs.hasMFDerivAt.comp s ((hasMFDerivAt_const x s).prodMk
        (hasMFDerivAt_id s))).hasFDerivAt
    refine h1.hasDerivAt.congr_deriv ?_
    exact (Manifold.extDeriv_constOfIsEmpty_apply f (x, s) hs ((0, 1) : E × ℝ)).symm.trans
      (hg s).symm
  refine (lineHomotopy_apply (continuous_line h x) t ![]).trans ?_
  refine (intervalIntegral.integral_congr fun s _ => (hg s).symm).trans ?_
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable a t)

/-- On smooth forms the operator is the primitive along the line. -/
theorem lineHomotopy_eq_linePrimitive
    {η : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (I.prod 𝓘(ℝ, ℝ)) η) :
    lineHomotopy I a η = Manifold.linePrimitive η a := by
  funext p
  obtain ⟨x, t⟩ := p
  ext v
  refine (lineHomotopy_apply (continuous_line hη x) t v).trans (Eq.trans ?_
    (Manifold.timeIntegral_apply (hη.isSmoothFormOn _) (mem_univ x) fun i => (v i).1).symm)
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h := Manifold.linePrimitive_eq_timeIntegral.apply_cons_add_smul.{_, 0, 0}
    (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from η (x, s)) 1 (0, 1) (fun i => ((v i).1, 0))
    fun i => (v i).2
  rw [one_smul, one_smul] at h
  refine Eq.trans (congrArg (fun w => η (x, s) (Fin.cons (0, 1) w : Fin (q + 1) → E × ℝ))
    (funext fun i => Prod.ext ?_ ?_)) h <;> simp

/-- On closed forms the operator is a homotopy from the identity to the restriction to the time
`a`. -/
theorem extDeriv_lineHomotopy [FiniteDimensional ℝ E]
    {η : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (I.prod 𝓘(ℝ, ℝ)) η)
    (hd : Manifold.extDeriv (I.prod 𝓘(ℝ, ℝ)) η = 0) :
    Manifold.extDeriv (I.prod 𝓘(ℝ, ℝ)) (lineHomotopy I a η) =
      η - Manifold.pullback (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (fun p : M × ℝ => (p.1, a)) η := by
  rw [lineHomotopy_eq_linePrimitive hη]
  funext p
  have hf : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞ (Prod.fst : M × ℝ → M) := contMDiff_fst
  have hg : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ fun x : M => (x, a) :=
    contMDiff_id.prodMk contMDiff_const
  have h := Manifold.pullback_comp (hg.mdifferentiable (by simp)) (hf.mdifferentiable (by simp)) η
  refine (Manifold.extDeriv_linePrimitive isOpen_univ (hη.isSmoothFormOn _)
    (fun p _ => congrFun hd p) (mem_univ p.1)).trans ?_
  rw [← h]
  rfl

end LineHomotopyTests

end Published3
