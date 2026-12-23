/-
Tests for the connection on the trivial bundle over a normed space given by a one-form.
-/
import Canon.Published2.GaugeTheory.OneForm
import Canon.Gauge.Connection.Sanity

/-!
# Tests for `Published2.GaugeTheory.ofOneForm`

* Every connection on the trivial bundle over a normed space comes from exactly one one-form, and
  the trivial connection from the zero form.
* The curvature is `∂ᵤ (A v) - ∂ᵥ (A u) + [A u, A v]`.
* For a matrix `X` in the Lie algebra the form `x dy ⊗ X` of the plane has the curvature `X`, and
  the forms `df ⊗ X` are flat.
-/

noncomputable section

namespace Published2.GaugeTheory.OneFormSanity

open scoped Manifold ContDiff

open Gauge Gauge.ConnectionSanity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝔸 : Type*} [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The value of the connection form on a tangent vector. -/
theorem ofOneForm_apply (A : E → E →L[ℝ] 𝔸) (hA : ContDiff ℝ ∞ A)
    (hG : ∀ x v, A x v ∈ lieAlgebra G) (x v : E) : ofOneForm A hA hG x ![v] = A x v :=
  rfl

/-- **Every connection comes from exactly one one-form.** -/
theorem bijective_ofOneForm : Function.Bijective
    fun A : {A : E → E →L[ℝ] 𝔸 // ContDiff ℝ ∞ A ∧ ∀ x v, A x v ∈ lieAlgebra G} =>
      ofOneForm A.1 A.2.1 A.2.2 := by
  constructor
  · intro A B h
    refine Subtype.ext (funext fun x => ContinuousLinearMap.ext fun v => ?_)
    exact congrArg (fun C : Connection 𝓘(ℝ, E) E G => C x ![v]) h
  · intro B
    let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸) (0 : Fin 1)
    have hB : ContDiff ℝ ∞ fun x : E => (show E [⋀^Fin 1]→L[ℝ] 𝔸 from B x) :=
      (Manifold.isSmoothForm_self_iff (E := E) (V := 𝔸) (k := 1) B.toFun).1 B.smooth'
    refine ⟨⟨fun x => e.symm (B x), e.symm.contDiff.comp hB, fun x v =>
      B.mem_lieAlgebra' x fun _ => v⟩, connection_ext _ _ fun x => ?_⟩
    exact e.apply_symm_apply (B x)

/-- The zero form gives the trivial connection. -/
theorem ofOneForm_zero : ofOneForm (0 : E → E →L[ℝ] 𝔸) contDiff_const
    (fun _ _ => zero_mem_lieAlgebra G) = Connection.trivial 𝓘(ℝ, E) E G := by
  refine connection_ext _ _ fun x => ?_
  exact map_zero (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸)
    (0 : Fin 1))

/-- **The curvature** of the connection of a one-form. -/
theorem curvature_ofOneForm (A : E → E →L[ℝ] 𝔸) (hA : ContDiff ℝ ∞ A)
    (hG : ∀ x v, A x v ∈ lieAlgebra G) (x u v : E) :
    (ofOneForm A hA hG).curvature x ![u, v] =
      fderiv ℝ A x u v - fderiv ℝ A x v u + (A x u * A x v - A x v * A x u) := by
  have h : ∀ w u : E, fderiv ℝ (fun y => A y w) x u = fderiv ℝ A x u w := fun w u => by
    have hd : DifferentiableAt ℝ A x := (hA.differentiable (by simp)).differentiableAt
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [← h, ← h]
  exact curvature_apply_normedSpace (ofOneForm A hA hG) x u v

/-- On the plane the form `x dy ⊗ X` has the curvature `X` on the two coordinate vectors, so it is
not flat for `X ≠ 0`. -/
theorem curvature_fst_smul_snd {X : 𝔸} (hX : X ∈ lieAlgebra G) (p : ℝ × ℝ) :
    (ofOneForm (fun p : ℝ × ℝ => p.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight X)
      (contDiff_fst.smul contDiff_const) (fun p v => by
        simpa [smul_smul] using smul_mem_lieAlgebra hX (p.1 * v.2))).curvature p ![(1, 0), (0, 1)] =
      X := by
  have h : fderiv ℝ (fun p : ℝ × ℝ => p.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight X) p =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight X) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight X)).fderiv
  refine (curvature_ofOneForm _ _ _ p _ _).trans ?_
  rw [h]
  simp

/-- The form `df ⊗ X` is smooth. -/
theorem contDiff_fderiv_smulRight {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (X : 𝔸) :
    ContDiff ℝ ∞ fun x => (fderiv ℝ f x).smulRight X :=
  ((ContinuousLinearMap.smulRightL ℝ E 𝔸).flip X).contDiff.comp (hf.fderiv_right (m := ∞) le_rfl)

/-- For a smooth function `f` the form `df ⊗ X` is flat. -/
theorem isFlat_fderiv_smulRight {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {X : 𝔸}
    (hX : X ∈ lieAlgebra G) :
    (ofOneForm (fun x => (fderiv ℝ f x).smulRight X) (contDiff_fderiv_smulRight hf X)
      (fun _ _ => smul_mem_lieAlgebra hX _)).IsFlat := by
  rw [isFlat_iff_forall_apply]
  intro (x : E) (u : E) (v : E)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) le_rfl).differentiable (by simp)).differentiableAt
  have h : fderiv ℝ (fun x => (fderiv ℝ f x).smulRight X) x =
      ((ContinuousLinearMap.smulRightL ℝ E 𝔸).flip X).comp (fderiv ℝ (fderiv ℝ f) x) :=
    (((ContinuousLinearMap.smulRightL ℝ E 𝔸).flip X).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have hs : fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
    (hf.contDiffAt.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq u v
  refine (curvature_ofOneForm _ _ _ x u v).trans ?_
  rw [h]
  simp [hs, smul_smul, mul_comm]

end Published2.GaugeTheory.OneFormSanity

end
