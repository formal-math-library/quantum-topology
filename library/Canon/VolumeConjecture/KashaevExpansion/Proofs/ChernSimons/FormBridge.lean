/-
The 2-form of a product of two gauges as a bundled alternating form.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.ExactDensity
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.ProductFormula
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The mixed form as a differential form

The 2-form `tr (g⁻¹ dg ∧ dh h⁻¹)` is bundled, so that its exterior derivative is the one of the
Stokes theorem of `ExactDensity`; it is invariant for a gauge `g` and a map `h` that the group
moves up to sign.

## Main definitions

* `VolumeConjecture.Expansion.pairForm`: the alternating form of a bilinear map.
* `VolumeConjecture.Expansion.mixedTwoForm`: the form `tr (g⁻¹ dg ∧ dh h⁻¹)`.

## Main results

* `VolumeConjecture.Expansion.extDeriv_tangentBasis`
* `VolumeConjecture.Expansion.coordinateCurl_mixedForm`
* `VolumeConjecture.Expansion.isInvariantForm_mixedTwoForm`
-/

noncomputable section

open Filter Topology Matrix ContinuousAlternatingMap Set
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (tangentBasis)

/-- The alternating form of a bilinear map, linear in it. -/
def pairForm : (ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ) →L[ℝ] (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ :=
  (alternatizeUncurryFinCLM ℝ (ℂ × ℝ) ℂ).comp
    (ContinuousLinearMap.compL ℝ (ℂ × ℝ) (ℂ × ℝ →L[ℝ] ℂ) ((ℂ × ℝ) [⋀^Fin 1]→L[ℝ] ℂ)
      (ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap)

/-- The values of the alternating form of a bilinear map. -/
theorem pairForm_apply (L : ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ) (v : Fin 2 → ℂ × ℝ) :
    pairForm L v = L (v 0) (v 1) - L (v 1) (v 0) := by
  show alternatizeUncurryFin _ v = _
  simp [alternatizeUncurryFin_apply, Fin.sum_univ_two, Fin.removeNth, sub_eq_add_neg]

/-- The exterior derivative of a 2-form on the coordinate vectors. -/
theorem extDeriv_tangentBasis {η : ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ} {x : ℂ × ℝ}
    (hη : DifferentiableAt ℝ η x) :
    extDeriv η x tangentBasis = coordinateCurl (fun y u v => η y ![u, v]) x := by
  have h0 : (0 : Fin 3).removeNth tangentBasis = ![(Complex.I, 0), (0, 1)] := by
    funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth tangentBasis = ![(1, 0), (0, 1)] := by
    funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth tangentBasis = ![(1, 0), (Complex.I, 0)] := by
    funext i; fin_cases i <;> rfl
  have hswap : (fun y => η y ![(0, 1), (1, 0)]) = fun y => -η y ![(1, 0), (0, 1)] := by
    funext y
    rw [show (![(0, 1), (1, 0)] : Fin 2 → ℂ × ℝ) = ![(1, 0), (0, 1)] ∘ Equiv.swap 0 1 from by
      funext i; fin_cases i <;> rfl]
    exact (η y).toAlternatingMap.map_swap _ (by decide : (0 : Fin 2) ≠ 1)
  rw [extDeriv_apply hη, Fin.sum_univ_three, h0, h1, h2, coordinateCurl, hswap, fderiv_fun_neg]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    neg_one_sq, _root_.neg_apply]
  rfl

/-- Multiplication of entries of matrices. -/
def mulEntries : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  (LinearMap.mk₂ ℝ (fun a b => of.symm (of a * of b))
    (fun a a' b => by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
    (fun r a b => by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
    (fun a b b' => by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
    fun r a b => by ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    ).toContinuousBilinearMap

/-- The trace of a product of matrices, on entries. -/
def traceMulEntries : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ :=
  (LinearMap.mk₂ ℝ (fun a b => (of a * of b).trace)
    (fun a a' b => by simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    (fun r a b => by simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    (fun a b b' => by simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    fun r a b => by simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
    ).toContinuousBilinearMap

/-- The adjugate, on entries. -/
def adjugateEntries : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => of.symm (of a).adjugate
      map_add' := fun a b => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;> ring
      map_smul' := fun r a => by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] }

variable {g h : UpperHalfSpace → SL(2, ℂ)}

/-- The form `g⁻¹ dg` at a point, as a linear map to entries. -/
def leftMap (g : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : ℂ × ℝ →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  (mulEntries (adjugateEntries (gaugeEntries g x))).comp (fderiv ℝ (gaugeEntries g) x)

/-- The form `dh h⁻¹` at a point, as a linear map to entries. -/
def rightMap (h : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : ℂ × ℝ →L[ℝ] (Fin 2 → Fin 2 → ℂ) :=
  (mulEntries.flip (adjugateEntries (gaugeEntries h x))).comp (fderiv ℝ (gaugeEntries h) x)

/-- The linear map to entries is the form `g⁻¹ dg`. -/
theorem of_leftMap (g : UpperHalfSpace → SL(2, ℂ)) (x v : ℂ × ℝ) :
    of (leftMap g x v) = leftForm g x v :=
  rfl

/-- The 2-form `tr (g⁻¹ dg ∧ dh h⁻¹)`. -/
def mixedTwoForm (g h : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ :=
  pairForm ((traceMulEntries.comp (leftMap g x)).flip.comp (rightMap h x)).flip

/-- The bundled 2-form has the values of the mixed form. -/
theorem mixedTwoForm_apply (g h : UpperHalfSpace → SL(2, ℂ)) (x : ℂ × ℝ) (v : Fin 2 → ℂ × ℝ) :
    mixedTwoForm g h x v = mixedForm g h x (v 0) (v 1) := by
  rw [mixedTwoForm, pairForm_apply, mixedForm, Matrix.trace_sub]
  rfl

/-- The form of two maps of class two is of class one. -/
theorem contDiffOn_mixedTwoForm (hg : ContDiffOn ℝ 2 (gaugeEntries g) {x | 0 < x.2})
    (hh : ContDiffOn ℝ 2 (gaugeEntries h) {x | 0 < x.2}) :
    ContDiffOn ℝ 1 (mixedTwoForm g h) {x | 0 < x.2} := by
  have hl : ContDiffOn ℝ 1 (leftMap g) {x | 0 < x.2} :=
    (mulEntries.contDiff.comp_contDiffOn (adjugateEntries.contDiff.comp_contDiffOn
      (hg.of_le one_le_two))).clm_comp (hg.fderiv_of_isOpen isOpen_upperHalf (by norm_num))
  have hr : ContDiffOn ℝ 1 (rightMap h) {x | 0 < x.2} :=
    (mulEntries.flip.contDiff.comp_contDiffOn (adjugateEntries.contDiff.comp_contDiffOn
      (hh.of_le one_le_two))).clm_comp (hh.fderiv_of_isOpen isOpen_upperHalf (by norm_num))
  unfold mixedTwoForm
  have hA : ContDiff ℝ 1 (pairForm : (ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ) → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ)
      (F := (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) pairForm
  refine hA.comp_contDiffOn ?_
  have hF₁ : ContDiff ℝ 1 fun L : ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ => L.flip :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ)
      (F := ℂ × ℝ →L[ℝ] ℂ × ℝ →L[ℝ] ℂ)
      ((ContinuousLinearMap.flipₗᵢ ℝ (ℂ × ℝ) (ℂ × ℝ) ℂ).toContinuousLinearEquiv : _ →L[ℝ] _)
  have hF₂ : ContDiff ℝ 1
      fun L : ℂ × ℝ →L[ℝ] (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ => L.flip :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ℂ × ℝ →L[ℝ] (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ)
      (F := (Fin 2 → Fin 2 → ℂ) →L[ℝ] ℂ × ℝ →L[ℝ] ℂ)
      ((ContinuousLinearMap.flipₗᵢ ℝ (ℂ × ℝ) (Fin 2 → Fin 2 → ℂ) ℂ).toContinuousLinearEquiv :
        _ →L[ℝ] _)
  refine hF₁.comp_contDiffOn (ContDiffOn.clm_comp ?_ hr)
  exact hF₂.comp_contDiffOn (contDiffOn_const.clm_comp hl)

/-- The coefficient of the differential of the mixed form. -/
theorem coordinateCurl_mixedForm (hg : ContDiffOn ℝ 2 (gaugeEntries g) {x | 0 < x.2})
    (hh : ContDiffOn ℝ 2 (gaugeEntries h) {x | 0 < x.2}) {x : ℂ × ℝ} (hx : 0 < x.2) :
    extDeriv (mixedTwoForm g h) x tangentBasis = coordinateCurl (mixedForm g h) x := by
  rw [extDeriv_tangentBasis (((contDiffOn_mixedTwoForm hg hh).contDiffAt
    (isOpen_upperHalf.mem_nhds hx)).differentiableAt one_ne_zero)]
  congr 1
  funext y u v
  exact mixedTwoForm_apply g h y ![u, v]

/-- The form `g⁻¹ dg` is pulled back by isometries and does not see a constant on the left. -/
theorem leftForm_comp (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (c : SL(2, ℂ))
    {g g' : UpperHalfSpace → SL(2, ℂ)} {p : UpperHalfSpace}
    (hg : DifferentiableAt ℝ (gaugeEntries g) (coords (f p)))
    (heq : ∀ᶠ q in 𝓝 p, g' q = c * g (f q)) (v : ℂ × ℝ) :
    leftForm g' (coords p) v =
      leftForm g (coords (f p)) (fderiv ℝ (coordinateMap f) (coords p) v) := by
  obtain ⟨hval, hder⟩ := gaugeEntries_mul_comp f c hg heq
  rw [leftForm, leftForm, hval, hder, of_mulLeftEntries, of_mulLeftEntries, adjugate_mul_distrib,
    Matrix.mul_assoc (of _).adjugate, ← Matrix.mul_assoc (c : Matrix (Fin 2) (Fin 2) ℂ).adjugate,
    adjugate_mul, show (c : Matrix (Fin 2) (Fin 2) ℂ).det = 1 from c.2, one_smul, Matrix.one_mul]

/-- The form `dh h⁻¹` is pulled back by Möbius transformations and does not see a central constant
on the left. -/
theorem rightForm_moebius (a c : SL(2, ℂ)) (hc : c = 1 ∨ c = -1)
    {h h' : UpperHalfSpace → SL(2, ℂ)} {p : UpperHalfSpace}
    (hh : DifferentiableAt ℝ (gaugeEntries h) (coords (moebius a p)))
    (heq : ∀ᶠ q in 𝓝 p, h' q = c * h (moebius a q)) (v : ℂ × ℝ) :
    rightForm h' (coords p) v =
      rightForm h (coords (moebius a p)) (fderiv ℝ (coordinateMap (moebius a)) (coords p) v) := by
  obtain ⟨hval, hder⟩ := gaugeEntries_mul_comp (moebius a) c hh heq
  rw [rightForm, rightForm, hval, hder, of_mulLeftEntries, of_mulLeftEntries]
  rcases hc with rfl | rfl <;> simp [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- A continuous map that an isometry moves up to sign is near every point moved by one sign. -/
theorem exists_sign_eventually_eq (hh : ContinuousOn (gaugeEntries h) {x | 0 < x.2})
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace)
    (hγ : ∀ q, h (γ q) = h q ∨ h (γ q) = -h q) :
    ∃ c : SL(2, ℂ), (c = 1 ∨ c = -1) ∧ ∀ᶠ q in 𝓝 p, h q = c * h (γ q) := by
  have hc := continuous_of_gaugeEntries hh
  have hn := continuous_specialLinearGroup_neg.comp hc
  rcases hγ p with e | e
  · refine ⟨1, Or.inl rfl, ?_⟩
    filter_upwards [(isOpen_ne_fun (hc.comp γ.continuous) hn).mem_nhds
      (show h (γ p) ≠ -h p by rw [e]; exact ne_neg_self _)] with q hq
    rw [one_mul, (hγ q).resolve_right hq]
  · refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [(isOpen_ne_fun (hc.comp γ.continuous) hc).mem_nhds
      (show h (γ p) ≠ h p by rw [e]; exact (ne_neg_self _).symm)] with q hq
    rw [(hγ q).resolve_left hq, neg_one_mul, neg_neg]

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The mixed form is invariant when the group moves the first map by matrices on the left and
the second up to sign. -/
theorem isInvariantForm_mixedTwoForm
    (hg : ContDiffOn ℝ 1 (gaugeEntries g) {x | 0 < x.2})
    (hh : ContDiffOn ℝ 1 (gaugeEntries h) {x | 0 < x.2})
    (hgγ : ∀ (γ : Γ) (p : UpperHalfSpace), ∃ a c : SL(2, ℂ), moebius a = γ ∧
      ∀ᶠ q in 𝓝 p, g q = c * g (moebius a q))
    (hhγ : ∀ (γ : Γ) (p : UpperHalfSpace), h (γ • p) = h p ∨ h (γ • p) = -h p) :
    IsInvariantForm Γ (mixedTwoForm g h) := by
  intro γ p
  obtain ⟨a, c, ha, heq⟩ := hgγ γ p
  obtain ⟨c', hc', heq'⟩ := exists_sign_eventually_eq hh.continuousOn γ.1 p (hhγ γ)
  rw [show γ • p = moebius a p by rw [ha]; rfl, ← ha]
  rw [← ha] at heq'
  have hd : ∀ {k : UpperHalfSpace → SL(2, ℂ)}, ContDiffOn ℝ 1 (gaugeEntries k) {x | 0 < x.2} →
      DifferentiableAt ℝ (gaugeEntries k) (coords (moebius a p)) := fun hk =>
    (hk.contDiffAt (isOpen_upperHalf.mem_nhds (moebius a p).t_pos)).differentiableAt one_ne_zero
  ext v
  rw [compContinuousLinearMap_apply, mixedTwoForm_apply, mixedTwoForm_apply, mixedForm, mixedForm,
    leftForm_comp (moebius a) c (hd hg) heq, leftForm_comp (moebius a) c (hd hg) heq,
    rightForm_moebius a c' hc' (hd hh) heq', rightForm_moebius a c' hc' (hd hh) heq']
  rfl

end VolumeConjecture.Expansion

end
