/-
Tests for functions as zero-forms, differentials and pullbacks.
-/
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Published2.DifferentialForm.Basic
import Canon.Supergeometry.PiTangent
import Canon.Teichmuller.TwoFormPullback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for `Published2.DifferentialForm`

* The forms of degree zero are exactly the functions, smooth forms being smooth functions.
* The differential is the exterior derivative of a function; it obeys the product rule, and on a
  connected manifold it vanishes only for constants.
* The pullback is functorial, commutes with the exterior derivative, and agrees with the pullbacks
  of two-forms and of families of forms defined elsewhere.
* In polar coordinates `dx ∧ dy` is `r dr ∧ dθ`.
-/

namespace Published2.DifferentialFormSanity

open DifferentialForm
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- Every form of degree zero is given by exactly one function. -/
theorem ofFunction_bijective :
    Function.Bijective fun f : M → V => ofFunction I f := by
  refine ⟨fun f g h => funext fun x => ?_, fun η => ⟨fun x => η x ![], ?_⟩⟩
  · exact congrArg (fun (θ : TangentSpace I x [⋀^Fin 0]→L[ℝ] V) => θ ![]) (congrFun h x)
  · funext x
    ext v
    exact congrArg (η x) (Subsingleton.elim _ _)

/-- The value of the differential on a tangent vector. -/
theorem differential_apply (f : M → V) (x : M) (v : TangentSpace I x) :
    differential I f x ![v] = mfderiv I 𝓘(ℝ, V) f x v := rfl

/-- The differential of a constant function is zero. -/
theorem differential_const (c : V) : differential I (fun _ : M => c) = 0 := by
  funext x
  ext v
  change mfderiv I 𝓘(ℝ, V) (fun _ : M => c) x (v 0) = 0
  rw [mfderiv_const]
  rfl

/-- The product rule `d(fg) = f dg + g df`. -/
theorem differential_mul {f g : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (hg : MDifferentiable I 𝓘(ℝ) g) (x : M) :
    differential I (f * g) x = f x • differential I g x + g x • differential I f x := by
  ext v
  have h := ((hf x).hasMFDerivAt.mul (hg x).hasMFDerivAt).mfderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => L (v 0)) h

/-- The pullback of a function is its composition with the map. -/
theorem pullback_ofFunction (g : M → N) (f : N → V) :
    pullback I J g (ofFunction J f) = ofFunction I (f ∘ g) := by
  funext x
  ext v
  rfl

/-- The pullback of `df` is `d(f ∘ g)`. -/
theorem pullback_differential {g : M → N} {f : N → V} (hg : MDifferentiable I J g)
    (hf : MDifferentiable J 𝓘(ℝ, V) f) :
    pullback I J g (differential J f) = differential I (f ∘ g) := by
  funext x
  ext v
  have h := mfderiv_comp x (hf (g x)) (hg x)
  change mfderiv J 𝓘(ℝ, V) f (g x) (mfderiv I J g x (v 0)) = mfderiv I 𝓘(ℝ, V) (f ∘ g) x (v 0)
  rw [h]
  rfl

/-- The pullback along the identity. -/
theorem pullback_id (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) :
    pullback I I id η = η := by
  funext x
  ext v
  change η x (fun i => mfderiv I I id x (v i)) = η x v
  rw [mfderiv_id]
  rfl

/-- The pullback along a composition. -/
theorem pullback_comp {g : M → N} {h : N → P} (hg : MDifferentiable I J g)
    (hh : MDifferentiable J K h) (η : (z : P) → TangentSpace K z [⋀^Fin k]→L[ℝ] V) :
    pullback I K (h ∘ g) η = pullback I J g (pullback J K h η) := by
  funext x
  ext v
  change η (h (g x)) (fun i => mfderiv I K (h ∘ g) x (v i)) =
    η (h (g x)) fun i => mfderiv J K h (g x) (mfderiv I J g x (v i))
  rw [mfderiv_comp x (hh (g x)) (hg x)]
  rfl

/-- The pullback of a form of positive degree along a constant map is zero. -/
theorem pullback_const (c : N) (η : (y : N) → TangentSpace J y [⋀^Fin (k + 1)]→L[ℝ] V) :
    pullback I J (fun _ : M => c) η = 0 := by
  funext x
  ext v
  change η c (fun i => mfderiv I J (fun _ : M => c) x (v i)) = 0
  rw [mfderiv_const]
  exact (η c).map_coord_zero 0 rfl

/-- The pullback of real two-forms is `Manifold.pullbackTwoForm`. -/
theorem pullback_eq_pullbackTwoForm (g : M → N)
    (η : (y : N) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ) :
    pullback I J g η = Manifold.pullbackTwoForm I J g η := rfl

/-- On normed spaces the values of the pullback of a real two-form on pairs of vectors are
`Teichmuller.pullbackTwoForm` of its values. -/
theorem pullback_apply_eq_pullbackTwoForm (g : E → E')
    (η : (y : E') → TangentSpace 𝓘(ℝ, E') y [⋀^Fin 2]→L[ℝ] ℝ) (x v w : E) :
    pullback 𝓘(ℝ, E) 𝓘(ℝ, E') g η x ![v, w] =
      Teichmuller.pullbackTwoForm g (fun y a b => η y ![a, b]) x v w := by
  change η (g x) (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g x (![v, w] i)) =
    η (g x) ![fderiv ℝ g x v, fderiv ℝ g x w]
  rw [mfderiv_eq_fderiv]
  congr 1
  funext i
  fin_cases i <;> rfl

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- A function is smooth exactly when it is a smooth form. -/
theorem isSmoothForm_ofFunction_iff (f : M → V) :
    Manifold.IsSmoothForm I (ofFunction I f) ↔ ContMDiff I 𝓘(ℝ, V) ∞ f :=
  Manifold.isSmoothForm_constOfIsEmpty_iff f

/-- The differential is the exterior derivative of a function. -/
theorem extDeriv_ofFunction {f : M → V} (hf : MDifferentiable I 𝓘(ℝ, V) f) :
    Manifold.extDeriv I (ofFunction I f) = differential I f := by
  funext x
  ext v
  have h := Manifold.extDeriv_constOfIsEmpty_apply f x (hf x) (v 0)
  have hv : v = ![v 0] := List.ofFn_inj.1 rfl
  rw [hv]
  exact h

/-- The differential of a smooth function is a smooth form. -/
theorem isSmoothForm_differential {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    Manifold.IsSmoothForm I (differential I f) := by
  rw [← extDeriv_ofFunction (hf.mdifferentiable (by simp))]
  exact ((isSmoothForm_ofFunction_iff f).2 hf).extDeriv

/-- The differential of a smooth function is closed. -/
theorem extDeriv_differential {f : M → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    Manifold.extDeriv I (differential I f) = 0 := by
  rw [← extDeriv_ofFunction (hf.mdifferentiable (by simp))]
  exact Manifold.extDeriv_extDeriv ((isSmoothForm_ofFunction_iff f).2 hf)

/-- On a connected manifold only the constant functions have zero differential. -/
theorem eq_of_differential_eq_zero [PreconnectedSpace M] {f : M → V}
    (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (h : differential I f = 0) (x y : M) : f x = f y := by
  have h1 := Manifold.eq_of_extDeriv_eq_zero ((isSmoothForm_ofFunction_iff f).2 hf)
    ((extDeriv_ofFunction (hf.mdifferentiable (by simp))).trans h)
  exact h1 x y

/-- The pullback of a smooth form along a smooth map is smooth. -/
theorem isSmoothForm_pullback {g : M → N} (hg : ContMDiff I J ∞ g)
    {η : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] V} (hη : Manifold.IsSmoothForm J η) :
    Manifold.IsSmoothForm I (pullback I J g η) :=
  hη.pullback hg

/-- The exterior derivative commutes with pullbacks. -/
theorem extDeriv_pullback {g : M → N} (hg : ContMDiff I J ∞ g)
    {η : (y : N) → TangentSpace J y [⋀^Fin k]→L[ℝ] V} (hη : Manifold.IsSmoothForm J η) :
    Manifold.extDeriv I (pullback I J g η) = pullback I J g (Manifold.extDeriv J η) :=
  Manifold.extDeriv_pullback hη hg

omit [IsManifold J ∞ N] in
/-- The pullback of a family of forms of all degrees is the pullback in each degree. -/
theorem pullbackForms_apply (g : C^∞⟮I, M; J, N⟯)
    (η : ∀ q : ℕ, (y : N) → TangentSpace J y [⋀^Fin q]→L[ℝ] ℝ) (q : ℕ) :
    Supermanifold.pullbackForms g η q = pullback I J g (η q) := rfl

end General

/-! ### Examples -/

/-- The zero-form of the identity function of `ℝ` has the value `1` at `1`. -/
theorem ofFunction_one : ofFunction 𝓘(ℝ) (fun t : ℝ => t) 1 ![] = 1 := rfl

/-- On a normed space the differential is the Fréchet derivative. -/
theorem differential_eq_fderiv {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E → V) (x v : E) :
    differential 𝓘(ℝ, E) f x ![v] = fderiv ℝ f x v :=
  congrArg (fun L : E →L[ℝ] V => L v) mfderiv_eq_fderiv

/-- The differential of the square function at `3` takes the value `6` on the unit vector. -/
theorem differential_sq : differential 𝓘(ℝ) (fun t : ℝ => t ^ 2) 3 ![(1 : ℝ)] = 6 := by
  refine (differential_eq_fderiv _ 3 1).trans ?_
  change deriv (fun t : ℝ => t ^ 2) 3 = 6
  norm_num

/-- The pullback of `t dt` along the square function is `2 s³ ds`. -/
theorem pullback_sq (s : ℝ) :
    pullback 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => t ^ 2)
      (fun t : ℝ => ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
        (t • ContinuousLinearMap.id ℝ ℝ)) s ![(1 : ℝ)] = 2 * s ^ 3 := by
  have h : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => t ^ 2) s (1 : ℝ) = (2 * s : ℝ) :=
    (differential_eq_fderiv (fun t : ℝ => t ^ 2) s 1).trans
      (show deriv (fun t : ℝ => t ^ 2) s = 2 * s by simp)
  refine (congrArg (s ^ 2 * ·) h).trans ?_
  ring

/-- The area form `dx ∧ dy` of the plane. -/
private def area : (p : ℝ × ℝ) → TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.wedgeOne (I := 𝓘(ℝ, ℝ × ℝ)) (ContinuousLinearMap.mul ℝ ℝ)
    (differential 𝓘(ℝ, ℝ × ℝ) (Prod.fst : ℝ × ℝ → ℝ))
    (differential 𝓘(ℝ, ℝ × ℝ) (Prod.snd : ℝ × ℝ → ℝ))

/-- The area form is the determinant. -/
private theorem area_apply (p : ℝ × ℝ) (v : Fin 2 → ℝ × ℝ) :
    area p v = (v 0).1 * (v 1).2 - (v 1).1 * (v 0).2 := by
  have hv : v = ![v 0, v 1] := List.ofFn_inj.1 rfl
  have h1 : ∀ w : ℝ × ℝ, differential 𝓘(ℝ, ℝ × ℝ) (Prod.fst : ℝ × ℝ → ℝ) p ![w] = w.1 :=
    fun w => (differential_eq_fderiv _ p w).trans (by rw [fderiv_fst]; rfl)
  have h2 : ∀ w : ℝ × ℝ, differential 𝓘(ℝ, ℝ × ℝ) (Prod.snd : ℝ × ℝ → ℝ) p ![w] = w.2 :=
    fun w => (differential_eq_fderiv _ p w).trans (by rw [fderiv_snd]; rfl)
  have h := Manifold.wedgeOne_apply_one (I := 𝓘(ℝ, ℝ × ℝ)) (ContinuousLinearMap.mul ℝ ℝ)
    (differential 𝓘(ℝ, ℝ × ℝ) (Prod.fst : ℝ × ℝ → ℝ))
    (differential 𝓘(ℝ, ℝ × ℝ) (Prod.snd : ℝ × ℝ → ℝ)) p (v 0) (v 1)
  rw [h1, h2, h1, h2] at h
  exact (congrArg (area p) hv).trans h

/-- In polar coordinates the area form is `r dr ∧ dθ`. -/
theorem pullback_polar (p : ℝ × ℝ) :
    pullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) area p = p.1 • area p := by
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) _ p :=
    (hasFDerivAt_fst.mul hasFDerivAt_snd.cos).prodMk (hasFDerivAt_fst.mul hasFDerivAt_snd.sin)
  ext v
  have h1 := area_apply (p.1 * Real.cos p.2, p.1 * Real.sin p.2) fun i =>
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) p (v i)
  refine h1.trans ?_
  rw [mfderiv_eq_fderiv, hd.fderiv]
  refine Eq.trans ?_ (congrArg (p.1 * ·) (area_apply p v)).symm
  have h2 : ∀ a b : ℝ × ℝ,
      (p.1 * (-Real.sin p.2 * a.2) + Real.cos p.2 * a.1) *
          (p.1 * (Real.cos p.2 * b.2) + Real.sin p.2 * b.1) -
        (p.1 * (-Real.sin p.2 * b.2) + Real.cos p.2 * b.1) *
          (p.1 * (Real.cos p.2 * a.2) + Real.sin p.2 * a.1) = p.1 * (a.1 * b.2 - b.1 * a.2) :=
    fun a b => by
      linear_combination (p.1 * (a.1 * b.2 - b.1 * a.2)) * Real.sin_sq_add_cos_sq p.2
  exact h2 (v 0) (v 1)

end

end Published2.DifferentialFormSanity
