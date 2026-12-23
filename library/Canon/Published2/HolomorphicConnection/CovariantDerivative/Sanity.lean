/-
Tests for `Canon.Published2.HolomorphicConnection.CovariantDerivative`.
-/
import Canon.Published2.HolomorphicConnection.CovariantDerivative
import Canon.Lemmas.Manifold.Dolbeault.TensorNaturality
import Canon.Lemmas.Links2.HolomorphicConnection.VectorSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the covariant derivative of tensor valued forms

* In every chart the covariant derivative is computed by the same formula from the Christoffel
  symbols and the coefficients in that chart, so it does not depend on the preferred charts.
* It is again a smooth form of type `(0, q)`, so that it can be repeated.
* On a vector space it obeys the product rule for tensors applied to vector fields, and on functions
  it is `∂`.
* The hermitian metric `exp |z|² dz ⊗ dz̄` of the line is parallel for its Chern connection and not
  for the flat one.
-/

namespace Published2.HolomorphicConnection.CovariantDerivativeSanity

open scoped Manifold ContDiff ComplexConjugate
open Manifold Set
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q r : ℕ}

section Charts

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
  {Γ : X → E →L[ℂ] E →L[ℂ] E}
  {Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] CovariantTensor E r}

/-- The value in the chart at `x`. -/
theorem covariantDerivative_apply (hΓ : IsConnectionOneZero Γ) (hΦ : IsSmoothTensorForm Φ) (x : X)
    (u : Fin q → E) (v : Fin (r + 1) → E) :
    (show E [⋀^Fin q]→L[ℝ] CovariantTensor E (r + 1) from covariantDerivative Γ hΓ Φ hΦ x) u v =
      (2 : ℂ)⁻¹ * (fderiv ℝ (tensorFormInChart x Φ) (extChartAt 𝓘(ℂ, E) x x) (v 0) u (Fin.tail v) -
          I * fderiv ℝ (tensorFormInChart x Φ) (extChartAt 𝓘(ℂ, E) x x) (I • v 0) u (Fin.tail v)) -
        ∑ i, (show E [⋀^Fin q]→L[ℝ] CovariantTensor E r from Φ x) u
          (Function.update (Fin.tail v) i (Γ x (v 0) (v i.succ))) :=
  derivativeAt_apply _ _ _ u v

/-- The coefficients of a smooth form are differentiable. -/
theorem differentiableAt_tensorFormInChart (hΦ : IsSmoothTensorForm Φ) {a : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) : DifferentiableAt ℝ (tensorFormInChart a Φ) z :=
  ((hΦ.2 a).contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) a).mem_nhds hz)).differentiableAt
    (by simp)

/-- The derivative of the coefficients in one chart, computed in another one. -/
theorem fderiv_tensorFormInChart (hΦ : IsSmoothTensorForm Φ) {a b : X} {z : E}
    (hz : z ∈ chartOverlap (E := E) a b) (d : E) (u : Fin q → E) (w : Fin r → E) :
    fderiv ℝ (tensorFormInChart a Φ) z d u w =
      fderiv ℝ (tensorFormInChart b Φ) (chartChange a b z) (chartChangeDeriv a b z d)
          (fun l => chartChangeDeriv a b z (u l)) (fun i => chartChangeDeriv a b z (w i)) +
        (∑ l, tensorFormInChart b Φ (chartChange a b z)
          (Function.update (fun l => chartChangeDeriv a b z (u l)) l
            (fderiv ℂ (fderiv ℂ (chartChange a b)) z d (u l)))
          fun i => chartChangeDeriv a b z (w i)) +
        ∑ i, tensorFormInChart b Φ (chartChange a b z) (fun l => chartChangeDeriv a b z (u l))
          (Function.update (fun i => chartChangeDeriv a b z (w i)) i
            (fderiv ℂ (fderiv ℂ (chartChange a b)) z d (w i))) := by
  have hP := differentiableAt_tensorFormInChart hΦ (chartChange_mem_overlap hz).1
  have hf : HasFDerivAt (chartChange a b) ((chartChangeDeriv a b z).restrictScalars ℝ) z :=
    (hasFDerivAt_chartChange hz).restrictScalars ℝ
  have hJ : ∀ c : E, HasFDerivAt (fun y => chartChangeDeriv a b y c)
      (((fderiv ℂ (fderiv ℂ (chartChange a b)) z).flip c).restrictScalars ℝ) z := by
    intro c
    have h1 : DifferentiableAt ℂ (fderiv ℂ (chartChange a b)) z :=
      ((contDiffAt_chartChange hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    have h2 := (h1.hasFDerivAt.clm_apply (hasFDerivAt_const c z)).restrictScalars ℝ
    have h3 : (fun y => fderiv ℂ (chartChange a b) y c) =ᶠ[nhds z]
        fun y => chartChangeDeriv a b y c :=
      Filter.eventually_of_mem ((isOpen_chartOverlap a b).mem_nhds hz) fun y hy => by
        change fderiv ℂ (chartChange a b) y c = _
        rw [fderiv_chartChange hy]
    refine (h2.congr_of_eventuallyEq h3.symm).congr_fderiv ?_
    ext d
    simp
  have h1 := (hP.hasFDerivAt.comp z hf).continuousAlternatingMap_apply fun l => hJ (u l)
  have h2 := ((ContinuousMultilinearMap.restrictScalarsLinear ℝ).hasFDerivAt.comp z
    h1).continuousMultilinearMap_apply fun i => hJ (w i)
  have h3 := ((ContinuousMultilinearMap.restrictScalarsLinear ℝ).hasFDerivAt.comp z
    ((differentiableAt_tensorFormInChart hΦ
      hz.1).hasFDerivAt.continuousAlternatingMap_apply_const u)).continuousMultilinear_apply_const w
  have e : (fun y => tensorFormInChart a Φ y u w) =ᶠ[nhds z] fun y =>
      tensorFormInChart b Φ (chartChange a b y) (fun l => chartChangeDeriv a b y (u l))
        fun i => chartChangeDeriv a b y (w i) :=
    Filter.eventually_of_mem ((isOpen_chartOverlap a b).mem_nhds hz) fun y hy => by
      change tensorFormInChart a Φ y u w = _
      rw [tensorFormInChart_eq_chartChange Φ hy]
      rfl
  have h4 := DFunLike.congr_fun (h3.unique (h2.congr_of_eventuallyEq e)) d
  refine Eq.trans ?_ (h4.trans ?_) <;> simp

/-- In the chart at `x` the coefficients at `x` are those of the form. -/
theorem tensorFormInChart_extChartAt (Φ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ]
    CovariantTensor E r) (x : X) :
    tensorFormInChart x Φ (extChartAt 𝓘(ℂ, E) x x) = Φ x := by
  have hs : ∀ v : E, chartChangeDeriv x x (extChartAt 𝓘(ℂ, E) x x) v = v :=
    chartDeriv_self (mem_extChartAt_target x)
  have hx : (extChartAt 𝓘(ℂ, E) x).symm (extChartAt 𝓘(ℂ, E) x x) = x := extChartAt_to_inv x
  refine ContinuousAlternatingMap.ext fun u => ContinuousMultilinearMap.ext fun w => ?_
  have h := tensorFormInChart_apply Φ (mem_extChartAt_target (I := 𝓘(ℂ, E)) x) u w
  rw [hx] at h
  simpa only [hs] using h

/-- In every chart the covariant derivative is computed from the Christoffel symbols and the
coefficients in that chart. -/
theorem tensorFormInChart_covariantDerivative (hΓ : IsConnectionOneZero Γ)
    (hΦ : IsSmoothTensorForm Φ) {a : X} {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) a).target) :
    tensorFormInChart a (covariantDerivative Γ hΓ Φ hΦ) z =
      derivativeAt (christoffelInChart Γ a z) (fderiv ℝ (tensorFormInChart a Φ) z)
        (tensorFormInChart a Φ z) := by
  refine ContinuousAlternatingMap.ext fun u => ContinuousMultilinearMap.ext fun v => ?_
  obtain ⟨x, hx⟩ : ∃ x, (extChartAt 𝓘(ℂ, E) a).symm z = x := ⟨_, rfl⟩
  have hzx : z ∈ chartOverlap a x := hx ▸ mem_chartOverlap_self hz
  have hc : chartChange a x z = extChartAt 𝓘(ℂ, E) x x := congrArg (extChartAt 𝓘(ℂ, E) x) hx
  have hL := tensorFormInChart_apply (covariantDerivative Γ hΓ Φ hΦ) hz u v
  rw [hx] at hL
  rw [hL, covariantDerivative_apply hΓ hΦ, derivativeAt_apply, fderiv_tensorFormInChart hΦ hzx,
    fderiv_tensorFormInChart hΦ hzx, hc]
  set J := chartChangeDeriv a x z with hJ
  set F := fderiv ℂ (fderiv ℂ (chartChange a x)) z with hF
  set P := tensorFormInChart x Φ (extChartAt 𝓘(ℂ, E) x x) with hP
  have hA : IsAntilinearForm P := isAntilinearForm_tensorFormInChart hΦ (mem_extChartAt_target x)
  have hB : ∀ l, P (Function.update (fun l => J (u l)) l (F (I • v 0) (u l)))
      (fun i => J (Fin.tail v i)) =
      -(I * P (Function.update (fun l => J (u l)) l (F (v 0) (u l)))
        (fun i => J (Fin.tail v i))) := by
    intro l
    have h := hA (Function.update (fun l => J (u l)) l (F (v 0) (u l))) l
    rw [Function.update_idem, Function.update_self] at h
    rw [map_smul]
    exact DFunLike.congr_fun h fun i => J (Fin.tail v i)
  have hC : ∀ i, P (fun l => J (u l)) (Function.update (fun i => J (Fin.tail v i)) i
      (F (I • v 0) (Fin.tail v i))) = I * P (fun l => J (u l))
        (Function.update (fun i => J (Fin.tail v i)) i (F (v 0) (Fin.tail v i))) := by
    intro i
    rw [map_smul, smul_apply, ContinuousMultilinearMap.map_update_smul, smul_eq_mul]
  have hD : ∀ i, tensorFormInChart a Φ z u
      (Function.update (Fin.tail v) i (christoffelInChart Γ a z (v 0) (v i.succ))) =
      P (fun l => J (u l)) (Function.update (fun i => J (Fin.tail v i)) i
        (F (v 0) (Fin.tail v i))) +
      P (fun l => J (u l)) (Function.update (fun i => J (Fin.tail v i)) i
        (Γ x (J (v 0)) (J (v i.succ)))) := by
    intro i
    rw [← ContinuousMultilinearMap.map_update_add, tensorFormInChart_eq_chartChange Φ hzx, hc]
    change P (fun l => J (u l)) (fun k => J (Function.update (Fin.tail v) i _ k)) = _
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self, Function.update_self, christoffelInChart_eq_chartChange Γ hzx,
        chartDeriv_inv' hzx, hc, christoffelInChart_self]
      rfl
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]
  have hE : ∀ w w', (show E [⋀^Fin q]→L[ℝ] CovariantTensor E r from Φ x) w w' = P w w' := fun w w' =>
    DFunLike.congr_fun (DFunLike.congr_fun (tensorFormInChart_extChartAt Φ x).symm w) w'
  have hI : J (I • v 0) = I • J (v 0) := map_smul J _ _
  have hT : (Fin.tail fun l => J (v l)) = fun i => J (Fin.tail v i) := rfl
  simp only [hB, hC, hD, hE, hI, hT, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  generalize (∑ l, P (Function.update (fun l => J (u l)) l (F (v 0) (u l))) fun i =>
    J (Fin.tail v i)) = B
  generalize (∑ i, P (fun l => J (u l)) (Function.update (fun i => J (Fin.tail v i)) i
    (F (v 0) (Fin.tail v i)))) = C
  linear_combination -(2 : ℂ)⁻¹ * (B - C) * Complex.I_mul_I

/-- The covariant derivative is a smooth form of type `(0, q)` with values in the tensors of the
next rank. -/
theorem isSmoothTensorForm_covariantDerivative (hΓ : IsConnectionOneZero Γ)
    (hΦ : IsSmoothTensorForm Φ) : IsSmoothTensorForm (covariantDerivative Γ hΓ Φ hΦ) := by
  constructor
  · intro x u j
    refine ContinuousMultilinearMap.ext fun v => ?_
    have hn := (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x).mem_nhds (mem_extChartAt_target x)
    have hD : ∀ d : E, IsAntilinearForm
        (fderiv ℝ (tensorFormInChart x Φ) (extChartAt 𝓘(ℂ, E) x x) d) := fun d =>
      isAntilinearForm_fderiv (Filter.eventually_of_mem hn fun y hy =>
        isAntilinearForm_tensorFormInChart hΦ hy)
        (differentiableAt_tensorFormInChart hΦ (mem_extChartAt_target x)) d
    have hD' : ∀ d w, _ = _ := fun d w => DFunLike.congr_fun (hD d u j) w
    have hP : ∀ w, _ = _ := fun w => DFunLike.congr_fun (hΦ.1 x u j) w
    change (show E [⋀^Fin q]→L[ℝ] CovariantTensor E (r + 1) from
      covariantDerivative Γ hΓ Φ hΦ x) (Function.update u j (I • u j)) v =
      -(I * (show E [⋀^Fin q]→L[ℝ] CovariantTensor E (r + 1) from
        covariantDerivative Γ hΓ Φ hΦ x) u v)
    rw [covariantDerivative_apply hΓ hΦ, covariantDerivative_apply hΓ hΦ, hD', hD']
    simp only [hP]
    simp only [neg_apply, smul_apply, smul_eq_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  · intro a
    exact (contDiffOn_derivativeAt (hΓ a) ((hΦ.2 a).fderiv_of_isOpen (isOpen_extChartAt_target a)
      (by simp)) (hΦ.2 a)).congr fun z hz => tensorFormInChart_covariantDerivative hΓ hΦ hz

end Charts

section VectorSpace

variable {Γ : E → E →L[ℂ] E →L[ℂ] E} {Φ : E → E [⋀^Fin q]→L[ℝ] CovariantTensor E r}

/-- The value on a vector space. -/
theorem covariantDerivative_self (hΓ : IsConnectionOneZero Γ) (hΦ : IsSmoothTensorForm (X := E) Φ)
    (z : E) (u : Fin q → E) (v : Fin (r + 1) → E) :
    (show E [⋀^Fin q]→L[ℝ] CovariantTensor E (r + 1) from covariantDerivative Γ hΓ Φ hΦ z) u v =
      (2 : ℂ)⁻¹ * (fderiv ℝ Φ z (v 0) u (Fin.tail v) -
          I * fderiv ℝ Φ z (I • v 0) u (Fin.tail v)) -
        ∑ i, Φ z u (Function.update (Fin.tail v) i (Γ z (v 0) (v i.succ))) :=
  (covariantDerivative_apply hΓ hΦ z u v).trans (by
    rw [tensorFormInChart_vectorSpace]
    simp [chartAt_self_eq])

/-- The product rule: the part of type `(1, 0)` of the derivative of the function `Φ (Y₁, …, Yᵣ)` is
`∇Φ` applied to the fields plus the terms with `∇Yᵢ = ∂Yᵢ + Γ (·, Yᵢ)`. -/
theorem dholAt_apply_fields (hΓ : IsConnectionOneZero Γ) (hΦ : IsSmoothTensorForm (X := E) Φ)
    {Y : Fin r → E → E} {z : E} (hY : ∀ i, DifferentiableAt ℝ (Y i) z) (u : Fin q → E) (v : E) :
    dholAt (fun y => Φ y u fun i => Y i y) z v =
      (show E [⋀^Fin q]→L[ℝ] CovariantTensor E (r + 1) from covariantDerivative Γ hΓ Φ hΦ z) u
          (Fin.cons v fun i => Y i z) +
        ∑ i, Φ z u (Function.update (fun i => Y i z) i (dholAt (Y i) z v + Γ z v (Y i z))) := by
  have hd : DifferentiableAt ℝ Φ z :=
    (isSmoothTensorForm_iff_contDiff.1 hΦ).2.differentiable (by simp) z
  have h := ((ContinuousMultilinearMap.restrictScalarsLinear ℝ).hasFDerivAt.comp z
    (hd.hasFDerivAt.continuousAlternatingMap_apply_const u)).continuousMultilinearMap_apply
      fun i => (hY i).hasFDerivAt
  have h' : ∀ d, fderiv ℝ (fun y => Φ y u fun i => Y i y) z d = fderiv ℝ Φ z d u (fun i => Y i z) +
      ∑ i, Φ z u (Function.update (fun i => Y i z) i (fderiv ℝ (Y i) z d)) := fun d => by
    refine (DFunLike.congr_fun h.fderiv d).trans ?_
    simp
  refine Eq.trans ?_ (congrArg (· + _) (covariantDerivative_self hΓ hΦ z u _).symm)
  rw [dholAt_apply, h', h']
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ, ContinuousMultilinearMap.map_update_add,
    dholAt_apply, ContinuousMultilinearMap.map_update_smul, ContinuousMultilinearMap.map_update_sub,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

end VectorSpace

section Plane

/-- The symbols `(u, v) ↦ u₁ v` on the plane. -/
def planeSymbols : ℂ × ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ × ℂ := fun _ =>
  (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight (ContinuousLinearMap.id ℂ (ℂ × ℂ))

/-- They are a connection. -/
theorem isConnectionOneZero_planeSymbols : IsConnectionOneZero planeSymbols :=
  isConnectionOneZero_iff_contDiff.2 contDiff_const

/-- The one-form `dz₂` on the plane. -/
def secondCoordinate : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 0]→L[ℝ] CovariantTensor (ℂ × ℂ) 1 := fun _ =>
  ContinuousAlternatingMap.constOfIsEmpty ℝ (ℂ × ℂ) (Fin 0)
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).compContinuousMultilinearMap
      (ContinuousMultilinearMap.ofSubsingleton ℂ (ℂ × ℂ) (ℂ × ℂ) (0 : Fin 1)
        (ContinuousLinearMap.id ℂ (ℂ × ℂ))))

/-- It is smooth of type `(0, 0)`. -/
theorem isSmoothTensorForm_secondCoordinate :
    IsSmoothTensorForm (X := ℂ × ℂ) secondCoordinate :=
  isSmoothTensorForm_iff_contDiff.2
    ⟨fun _ _ j => j.elim0, contDiff_const⟩

/-- The covariant derivative of `dz₂` is `(v, w) ↦ - v₁ w₂`. -/
theorem covariantDerivative_secondCoordinate (z : ℂ × ℂ) (u : Fin 0 → ℂ × ℂ)
    (v : Fin 2 → ℂ × ℂ) :
    (show (ℂ × ℂ) [⋀^Fin 0]→L[ℝ] CovariantTensor (ℂ × ℂ) 2 from
      covariantDerivative planeSymbols isConnectionOneZero_planeSymbols secondCoordinate
        isSmoothTensorForm_secondCoordinate z) u v = -((v 0).1 * (v 1).2) := by
  refine (covariantDerivative_self _ isSmoothTensorForm_secondCoordinate z u v).trans ?_
  have h : fderiv ℝ secondCoordinate z = 0 := (hasFDerivAt_const (secondCoordinate 0) z).fderiv
  simp [h, secondCoordinate, planeSymbols]

end Plane

section Line

/-- The symbols of the Chern connection of the metric `exp |z|²` on the line. -/
def gaussSymbols (z : ℂ) : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := conj z • ContinuousLinearMap.mul ℂ ℂ

/-- They are a connection. -/
theorem isConnectionOneZero_gaussSymbols : IsConnectionOneZero gaussSymbols :=
  isConnectionOneZero_iff_contDiff.2
    (Complex.conjCLE.toContinuousLinearMap.smulRight (ContinuousLinearMap.mul ℂ ℂ)).contDiff

/-- The form `dz̄` with values in the cotangent space that sends `u` to `ū dz`. -/
def flatMetric : ℂ [⋀^Fin 1]→L[ℝ] CovariantTensor ℂ 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ (CovariantTensor ℂ 1) (0 : Fin 1)
    (Complex.conjCLE.toContinuousLinearMap.smulRight
      (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin 1) ℂ))

/-- The hermitian metric `exp |z|² dz ⊗ dz̄` as a form of type `(0, 1)` with values in one-forms. -/
def gaussMetric (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] CovariantTensor ℂ 1 :=
  Complex.exp (z * conj z) • flatMetric

/-- The metric is smooth of type `(0, 1)`. -/
theorem isSmoothTensorForm_gaussMetric : IsSmoothTensorForm (X := ℂ) gaussMetric := by
  refine isSmoothTensorForm_iff_contDiff.2 ⟨fun z v j => ?_, ?_⟩
  · obtain rfl := Subsingleton.elim j 0
    refine ContinuousMultilinearMap.ext fun w => ?_
    simp [gaussMetric, flatMetric]
    ring
  · have h : ContDiff ℝ ∞ fun z : ℂ => Complex.exp (z * conj z) :=
      (Complex.contDiff_exp (𝕜 := ℝ)).comp
        (contDiff_id.mul Complex.conjCLE.toContinuousLinearMap.contDiff)
    exact h.smul contDiff_const

/-- The derivative of the metric. -/
theorem fderiv_gaussMetric (z d : ℂ) (u v : Fin 1 → ℂ) : fderiv ℝ gaussMetric z d u v =
    Complex.exp (z * conj z) * (d * conj z + z * conj d) * (conj (u 0) * v 0) := by
  have h1 : HasFDerivAt (fun y : ℂ => y * conj y)
      (z • Complex.conjCLE.toContinuousLinearMap + conj z • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).mul Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  have h2 := (h1.cexp.smul_const flatMetric).fderiv
  refine (DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun h2 d) u) v).trans ?_
  simp [flatMetric, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
  ring

/-- The values of the covariant derivative of the metric for symbols `c z μ`. -/
theorem covariantDerivative_gaussMetric_apply {Γ : ℂ → ℂ →L[ℂ] ℂ →L[ℂ] ℂ}
    (hΓ : IsConnectionOneZero Γ) (z : ℂ) (u : Fin 1 → ℂ) (v : Fin 2 → ℂ) :
    (show ℂ [⋀^Fin 1]→L[ℝ] CovariantTensor ℂ 2 from
      covariantDerivative Γ hΓ gaussMetric isSmoothTensorForm_gaussMetric z) u v =
      Complex.exp (z * conj z) * conj (u 0) * (conj z * v 0 * v 1 - Γ z (v 0) (v 1)) := by
  refine (covariantDerivative_self hΓ isSmoothTensorForm_gaussMetric z u v).trans ?_
  rw [fderiv_gaussMetric, fderiv_gaussMetric]
  simp [gaussMetric, flatMetric, Fin.tail]
  linear_combination -(2 : ℂ)⁻¹ * Complex.exp (z * conj z) * conj (u 0) * v 1 *
    (v 0 * conj z - z * conj (v 0)) * Complex.I_mul_I

/-- The metric is parallel for its Chern connection and for no other. -/
theorem covariantDerivative_gaussMetric_eq_zero_iff {Γ : ℂ → ℂ →L[ℂ] ℂ →L[ℂ] ℂ}
    (hΓ : IsConnectionOneZero Γ) :
    covariantDerivative Γ hΓ gaussMetric isSmoothTensorForm_gaussMetric = 0 ↔
      ∀ z v w : ℂ, Γ z v w = conj z * v * w := by
  constructor
  · intro h z v w
    have h1 := covariantDerivative_gaussMetric_apply hΓ z 1 ![v, w]
    rw [h] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_left (by simp)
    exact (sub_eq_zero.1 h2).symm
  · intro h
    funext z
    refine ContinuousAlternatingMap.ext fun u => ContinuousMultilinearMap.ext fun v => ?_
    refine (covariantDerivative_gaussMetric_apply hΓ z u v).trans ?_
    rw [h, sub_self, mul_zero]
    rfl

end Line

end

end Published2.HolomorphicConnection.CovariantDerivativeSanity
