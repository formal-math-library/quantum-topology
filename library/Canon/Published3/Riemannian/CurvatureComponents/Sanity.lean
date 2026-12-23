/-
Tests for the components of the curvature tensor.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Published3.Riemannian.CurvatureComponents
import Canon.Published3.Riemannian.RiemannTensor
import Canon.Riemannian.Curvature.Sanity
import Canon.Riemannian.Ricci
import Mathlib.Tactic

/-!
# Tests for the components of the curvature tensor

* `R(∂_i, ∂_j) ∂_k = ∑_l R_ijk^l ∂_l`, and the formula
  `R_ijk^l = ∂_i Γ^l_jk − ∂_j Γ^l_ik + ∑_m (Γ^m_jk Γ^l_im − Γ^m_ik Γ^l_jm)`.
* Lowering the last index gives the covariant tensor `R_ijkl`.
* The antisymmetry in `i`, `j`, the first Bianchi identity, and the trace `∑_i R_ijk^i = Ric_jk`.
* Constant metrics have `R_ijk^l = 0`. Hyperbolic space has `R_ijk^l = g_ik δ_jl − g_jk δ_il`, so
  that `R_010^1 = 1`.
-/

namespace Published3.Riemannian.CurvatureComponentsSanity

open _root_.Riemannian (IsWarped IsMetricOn christoffel christoffelCLM christoffelCLM_apply)

variable {n : ℕ} {g : EuclideanSpace ℝ (Fin n) →
  EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}

/-- The components are those of the vector `R(∂_i, ∂_j) ∂_k = ∑_l R_ijk^l ∂_l`. -/
theorem sum_curvatureComponent_smul (i j k : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ l, curvatureComponent g i j k l y • EuclideanSpace.single l (1 : ℝ) =
      _root_.Riemannian.curvature g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) :=
  _root_.Riemannian.LeviCivita.sum_smul_single _

/-- Lowering the last index with the metric gives the covariant tensor
`R_ijkl = ∑ₘ R_ijk^m g_ml`. -/
theorem riemannTensor_eq_sum (i j k l : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    riemannTensor g ![i, j, k, l] y =
      ∑ m, curvatureComponent g i j k m y *
        g y (EuclideanSpace.single m 1) (EuclideanSpace.single l 1) := by
  conv_lhs =>
    rw [riemannTensor, ← _root_.Riemannian.LeviCivita.sum_smul_single
      (_root_.Riemannian.curvature _ _ _ _ _)]
  simp [curvatureComponent]

/-- The components are antisymmetric in the first two indices. -/
theorem curvatureComponent_antisymm (i j k l : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    curvatureComponent g i j k l y = -curvatureComponent g j i k l y := by
  rw [curvatureComponent, _root_.Riemannian.curvature_antisymm]
  rfl

/-- The first Bianchi identity `R_ijk^l + R_jki^l + R_kij^l = 0`. -/
theorem curvatureComponent_bianchi (hg : ∀ z u v, g z u v = g z v u) (i j k l : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) :
    curvatureComponent g i j k l y + curvatureComponent g j k i l y +
      curvatureComponent g k i j l y = 0 :=
  congrArg (fun v : EuclideanSpace ℝ (Fin n) => v l)
    (_root_.Riemannian.curvature_bianchi hg y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) (EuclideanSpace.single k 1))

/-- The trace `∑_i R_ijk^i` is the component `Ric_jk` of the Ricci tensor. -/
theorem sum_curvatureComponent_eq_ricci (j k : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i, curvatureComponent g i j k i y =
      _root_.Riemannian.ricci g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) :=
  rfl

/-- The components in terms of the Christoffel symbols `Γ^k_ij`:
`R_ijk^l = ∂_i Γ^l_jk − ∂_j Γ^l_ik + ∑_m (Γ^m_jk Γ^l_im − Γ^m_ik Γ^l_jm)`. -/
theorem curvatureComponent_eq {U : Set (EuclideanSpace ℝ (Fin n))} (hg : IsMetricOn g U)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U)
    {Γ : Fin n → Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hΓ : ∀ i j k z, Γ i j k z =
      christoffel g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) k)
    (i j k l : Fin n) :
    curvatureComponent g i j k l y =
      fderiv ℝ (Γ j k l) y (EuclideanSpace.single i 1) -
        fderiv ℝ (Γ i k l) y (EuclideanSpace.single j 1) +
        ∑ m, (Γ j k m y * Γ i m l y - Γ i k m y * Γ j m l y) := by
  have hd : ∀ a b c, fderiv ℝ (Γ a b l) y (EuclideanSpace.single c 1) = fderiv ℝ (fun z =>
      christoffel g z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) y
        (EuclideanSpace.single c 1) l := fun a b c => by
    have h : DifferentiableAt ℝ (fun z =>
        christoffelCLM g z (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) y :=
      ((hg.differentiableAt_christoffelCLM hy).clm_apply (differentiableAt_const _)).clm_apply
        (differentiableAt_const _)
    rw [funext (hΓ a b l)]
    exact _root_.Riemannian.LeviCivita.fderiv_clm_comp h (EuclideanSpace.proj l) _
  have hs : ∀ a (v : EuclideanSpace ℝ (Fin n)),
      christoffel g y (EuclideanSpace.single a 1) v l = ∑ m, v m * Γ a m l y := fun a v => by
    conv_lhs => rw [← christoffelCLM_apply, ← _root_.Riemannian.LeviCivita.sum_smul_single v]
    simp [hΓ]
  rw [curvatureComponent, _root_.Riemannian.curvature, hd, hd, Finset.sum_sub_distrib]
  simp only [PiLp.add_apply, PiLp.sub_apply, hs, ← hΓ]
  ring

/-- A constant metric is flat. -/
theorem curvatureComponent_const
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i j k l : Fin n)
    (y : EuclideanSpace ℝ (Fin n)) : curvatureComponent (fun _ => B) i j k l y = 0 := by
  rw [curvatureComponent, _root_.Riemannian.curvature_const]
  rfl

section Hyperbolic

variable {g : EuclideanSpace ℝ (Fin 3) →
  EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}

/-- Hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` has `R_ijk^l = g_ik δ_jl − g_jk δ_il`. -/
theorem curvatureComponent_hyperbolic (hg : IsWarped Real.exp Real.exp g) (i j k l : Fin 3)
    (y : EuclideanSpace ℝ (Fin 3)) :
    curvatureComponent g i j k l y =
      g y (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) * (if j = l then 1 else 0) -
        g y (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) * (if i = l then 1 else 0) := by
  rw [curvatureComponent, _root_.Riemannian.curvature_hyperbolic hg]
  simp [eq_comm]

/-- In hyperbolic space `R_010^1 = 1` at every point, for the coordinates `r`, `μ` with the numbers
`0`, `1`. -/
theorem curvatureComponent_hyperbolic_value
    (hg : ∀ y u v, g y u v = u 0 * v 0 + Real.exp (y 0) ^ 2 * (u 1 * v 1) +
      Real.exp (y 0) ^ 2 * (u 2 * v 2)) (y : EuclideanSpace ℝ (Fin 3)) :
    curvatureComponent g 0 1 0 1 y = 1 := by
  rw [curvatureComponent_hyperbolic hg, hg, hg]
  simp

end Hyperbolic

end Published3.Riemannian.CurvatureComponentsSanity
