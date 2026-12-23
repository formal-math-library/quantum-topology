/-
Tests for the two-form `dd^c φ` and for the Levi form.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.Links3.Complex.LeviForm
import Canon.Lemmas.Links3.Complex.NormSq
import Canon.Lemmas.Links3.Complex.Pluriharmonic
import Canon.Published2.LeviForm
import Canon.Published3.Complex.ConjugateDifferential.Sanity
import Canon.Published3.Complex.LeviForm

/-!
# Tests for `Published3.ddc` and `Published3.leviForm`

* On the plane `dd^c φ = Δφ dx ∧ dy`, and the Levi form of `|z|²` is `u v̄`.
* On a Hermitian vector space `dd^c ‖z‖²` is four times the symplectic form, and the Levi form of
  `‖z‖²` is the inner product.
* The Levi form is a Hermitian form, the matrix of the mixed second derivatives `∂²φ / ∂z ∂z̄`.
* `dd^c` vanishes on the real parts of holomorphic functions and on the logarithms of their absolute
  values, and commutes with the pull-back along holomorphic maps.
* `4 L(v, v)` is the Levi form of the almost complex manifold.
-/

namespace Published3

open scoped Manifold ContDiff InnerProductSpace Laplacian ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- **On the plane** `dd^c φ = Δφ dx ∧ dy`. -/
theorem ddc_plane {φ : ℂ → ℝ} {z : ℂ} (h : ContDiffAt ℝ 2 φ z) :
    ddc ℂ φ z ![(1 : ℂ), Complex.I] = Δ φ z :=
  ComplexForm.ddc_plane h

/-- On the plane `dd^c |z|² = 4 dx ∧ dy`. -/
theorem ddc_abs_sq (z : ℂ) : ddc ℂ (fun z : ℂ => ‖z‖ ^ 2) z ![(1 : ℂ), Complex.I] = 4 := by
  refine (ComplexForm.ddc_norm_sq z 1 Complex.I).trans ?_
  simp

/-- **The square of the norm**: `dd^c ‖z‖²` is four times the symplectic form of the Hermitian
vector space. -/
theorem ddc_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (z u v : H) :
    ddc H (fun z : H => ‖z‖ ^ 2) z ![u, v] = 4 * EmbeddedKahler.symplecticForm u v :=
  ComplexForm.ddc_norm_sq z u v

/-- **The real part of a holomorphic function** is pluriharmonic. -/
theorem ddc_re_eq_zero {f : X → ℂ} {x : X} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x) :
    ddc E (fun y => (f y).re) x = 0 := by
  simpa using ComplexForm.ddc_linear_comp hf Complex.reCLM 0

/-- **The logarithm of the absolute value** of a holomorphic function is pluriharmonic away from the
zeros. -/
theorem ddc_log_norm_eq_zero {f : X → ℂ} {x : X} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) ω f x)
    (h0 : f x ≠ 0) : ddc E (fun y => Real.log (‖f y‖ ^ 2)) x = 0 :=
  ComplexForm.ddc_log_norm_comp hf h0

/-- **The pull-back along a holomorphic map** `f` of `dd^c φ` is `dd^c (φ ∘ f)`. -/
theorem ddc_comp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace E' Y] [IsManifold 𝓘(ℂ, E') ω Y] {f : X → Y} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E') ω f x) {φ : Y → ℝ}
    (hφ : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, ℝ) 2 φ (f x)) (v : Fin 2 → E) :
    ddc E (φ ∘ f) x v = ddc E' φ (f x) fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (v i) :=
  DFunLike.congr_fun (ComplexForm.ddc_comp hf hφ) v

/-- **The mixed second derivatives**: the Levi form is `∂_u ∂̄_v φ`, for the derivatives
`∂_u = (D_u - i D_{i u}) / 2` and `∂̄_v = (D_v + i D_{i v}) / 2` of complex valued functions. -/
theorem leviForm_eq_del_delBar {φ : E → ℝ} {z : E} (h : ContDiffAt ℝ 2 φ z) (u v : E) :
    leviForm E φ z u v = ComplexForm.del (ComplexForm.delBar (fun w => (φ w : ℂ)) v) u z :=
  ComplexForm.leviForm_eq_del_delBar h u v

/-- The Levi form is complex linear in the first argument. -/
theorem leviForm_smul_left {φ : E → ℝ} {z : E} (h : ContDiffAt ℝ 2 φ z) (c : ℂ) (u v : E) :
    leviForm E φ z (c • u) v = c * leviForm E φ z u v :=
  ComplexForm.leviForm_smul_left h c u v

/-- The Levi form is Hermitian. -/
theorem leviForm_symm {φ : E → ℝ} {z : E} (h : ContDiffAt ℝ 2 φ z) (u v : E) :
    leviForm E φ z v u = conj (leviForm E φ z u v) :=
  ComplexForm.leviForm_symm h u v

/-- **Almost complex manifolds.**  For a differentiable function on a complex manifold, `4 L(v, v)`
is the value at `v` of the Levi form for the almost complex structure, the multiplication by `i`. -/
theorem four_mul_leviForm_self {φ : X → ℝ} (hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ) (x : X)
    (v : E) :
    4 * leviForm E φ x v v = Published2.leviForm (fun _ : X =>
      ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ : E →L[ℝ] E)) φ x v := by
  have h : (dc fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin 0)
      (φ x)) = Published2.conjugateDifferential (fun _ : X =>
        ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ : E →L[ℝ] E)) φ := by
    funext y
    refine ContinuousAlternatingMap.ext (M := E) fun w => ?_
    have hw : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    rw [hw]
    exact dc_function φ y (hφ y) (w 0)
  have h0 : ddc E φ x ![v, v] = 0 :=
    (show E [⋀^Fin 2]→L[ℝ] ℝ from ddc E φ x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  rw [leviForm, h0, ddc, h]
  push_cast
  rw [mul_zero, sub_zero, mul_div_cancel₀ _ (by norm_num)]
  rfl

/-- The Levi form of the square of the norm is the inner product. -/
theorem leviForm_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (z u v : H) :
    leviForm H (fun z : H => ‖z‖ ^ 2) z u v = ⟪v, u⟫_ℂ := by
  have h : ⟪v, u⟫_ℂ = (⟪u, v⟫_ℂ).re - (⟪u, v⟫_ℂ).im * Complex.I :=
    (inner_conj_symm v u).symm.trans
      (Complex.ext (by simp [-inner_conj_symm]) (by simp [-inner_conj_symm]))
  rw [leviForm, ComplexForm.ddc_norm_sq, ComplexForm.ddc_norm_sq, inner_smul_right,
    Complex.I_mul_im, h]
  push_cast
  ring

/-- On the plane the Levi form of `|z|²` is `u v̄`. -/
theorem leviForm_abs_sq (z u v : ℂ) :
    leviForm ℂ (fun z : ℂ => ‖z‖ ^ 2) z u v = u * conj v :=
  (leviForm_norm_sq z u v).trans (by simp)

end Published3
