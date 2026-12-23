/-
Tests for `Canon.Published2.DelBar`.
-/
import Canon.Published2.DelBar
import Canon.Published2.HolomorphicStrip
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Tests for the Cauchy-Riemann operator

* The holomorphic strips are the smooth maps with the boundary conditions on which `∂̄_J` vanishes.
* A holomorphic map between manifolds carries `∂̄_J u` to `∂̄_J` of the image of `u`.
* On the plane, with the structure `i`, the operator is twice the derivative by the conjugate
  coordinate.
* For an almost complex structure on the plane that depends on the point of the strip and on the
  value of the map, the operator is computed.
-/

namespace Published2.DelBarSanity

open DelBar HolomorphicStrip

open scoped ContDiff Manifold

section Manifold

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {X X' : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [TopologicalSpace X'] [ChartedSpace H' X']
  {J : ℝ → ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x}
  {J' : ℝ → ℝ → ∀ x : X', TangentSpace I' x →L[ℝ] TangentSpace I' x} {U : Set (ℝ × ℝ)}
  {u : ℝ × ℝ → X}

/-- A smooth map with the right boundary values is a holomorphic strip exactly when `∂̄_J` vanishes
on it. -/
theorem isStripOn_iff {J : ℝ → ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x} {Tα Tβ : Set X} :
    IsStripOn I J Tα Tβ U u ↔ UniqueDiffOn ℝ U ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u U ∧
      ∀ p ∈ U, delbar I (fun s _ => J s) U u p = 0 ∧ (p.1 = 1 → u p ∈ Tα) ∧ (p.1 = 0 → u p ∈ Tβ) :=
  Iff.rfl

/-- A holomorphic map `F` between manifolds carries `∂̄_J u` to `∂̄_J (F ∘ u)`. -/
theorem delbar_comp {F : X → X'} {p : ℝ × ℝ} (hF : MDifferentiableAt I I' F (u p))
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I u U p) (hU : UniqueDiffWithinAt ℝ U p)
    (hJ : ∀ v, mfderiv I I' F (u p) (J p.1 p.2 (u p) v) =
      J' p.1 p.2 (F (u p)) (mfderiv I I' F (u p) v)) :
    delbar I' J' U (F ∘ u) p = mfderiv I I' F (u p) (delbar I J U u p) := by
  have h := mfderiv_comp_mfderivWithin p hF hu (hU.uniqueMDiffWithinAt)
  have h' (v : ℝ × ℝ) : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I' (F ∘ u) U p v =
      mfderiv I I' F (u p) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u U p v) := by
    rw [h]
    rfl
  unfold delbar
  rw [h', h', map_add, hJ]
  rfl

end Manifold

/-- On the plane with the structure `i` the operator is twice the derivative by the conjugate
coordinate: it sends `a z + b z̄` to `2 b`. -/
theorem delbar_plane (a b : ℂ) {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hU : UniqueDiffWithinAt ℝ U p) :
    delbar 𝓘(ℝ, ℂ) (fun _ _ _ => (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)) U
      (fun q => a * (q.1 + q.2 * Complex.I) + b * (q.1 - q.2 * Complex.I)) p = (2 * b : ℂ) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => a * (q.1 + q.2 * Complex.I) + b * (q.1 - q.2 * Complex.I))
      (a • (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) +
        b • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
          (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) p := by
    refine ContinuousLinearMap.hasFDerivAt _ |>.congr_of_eventuallyEq (.of_forall fun q => ?_)
    simp [Complex.equivRealProdCLM_symm_apply]
    ring_nf
    simp
  unfold delbar
  rw [mfderivWithin_eq_fderivWithin, h.hasFDerivWithinAt.fderivWithin hU]
  change a * Complex.equivRealProdCLM.symm (1, 0) +
      b * (starRingEnd ℂ) (Complex.equivRealProdCLM.symm (1, 0)) +
    Complex.I * (a * Complex.equivRealProdCLM.symm (0, 1) +
      b * (starRingEnd ℂ) (Complex.equivRealProdCLM.symm (0, 1))) = 2 * b
  simp only [Complex.equivRealProdCLM_symm_apply]
  simp
  linear_combination (a - b) * Complex.I_mul_I

/-- The almost complex structure `(x, y) ↦ (-a y, a⁻¹ x)` on the plane. -/
noncomputable def stretched (a : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- Its square is `-1`. -/
theorem stretched_stretched {a : ℝ} (ha : a ≠ 0) (v : ℝ × ℝ) :
    stretched a (stretched a v) = -v := by
  ext <;> simp [stretched, ha]

/-- **A structure that depends on everything.**  With the factor `exp (s + 2 t + x)` at the time
`(s, t)` and the value `(x, y)`, the map `(s + 3 t, 5 s + 7 t)` is sent to the vector field
`(1 - 7 exp (2 s + 5 t), 5 + 3 exp (-2 s - 5 t))`. -/
theorem delbar_stretched {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hU : UniqueDiffWithinAt ℝ U p) :
    delbar 𝓘(ℝ, ℝ × ℝ) (fun s t v => stretched (Real.exp (s + 2 * t + v.1))) U
      (fun q => (q.1 + 3 * q.2, 5 * q.1 + 7 * q.2)) p =
      ((1 - 7 * Real.exp (2 * p.1 + 5 * p.2), 5 + 3 * Real.exp (-(2 * p.1 + 5 * p.2))) :
        ℝ × ℝ) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := .prod (.fst ℝ ℝ ℝ + (3 : ℝ) • .snd ℝ ℝ ℝ)
    ((5 : ℝ) • .fst ℝ ℝ ℝ + (7 : ℝ) • .snd ℝ ℝ ℝ)
  have h : HasFDerivAt (fun q : ℝ × ℝ => (q.1 + 3 * q.2, 5 * q.1 + 7 * q.2)) L p := L.hasFDerivAt
  unfold delbar
  rw [mfderivWithin_eq_fderivWithin, h.hasFDerivWithinAt.fderivWithin hU]
  have he : p.1 + 2 * p.2 + (p.1 + 3 * p.2) = 2 * p.1 + 5 * p.2 := by ring
  refine Prod.ext ?_ ?_
  · change (1 + 3 * 0 : ℝ) + -Real.exp (p.1 + 2 * p.2 + (p.1 + 3 * p.2)) * (5 * 0 + 7 * 1) = _
    rw [he]
    ring
  · change (5 * 1 + 7 * 0 : ℝ) + (Real.exp (p.1 + 2 * p.2 + (p.1 + 3 * p.2)))⁻¹ * (0 + 3 * 1) = _
    rw [he, Real.exp_neg]
    ring

end Published2.DelBarSanity
