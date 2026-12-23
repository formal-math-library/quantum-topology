import Canon.CobordismGeneral.Generation.Proofs.Analysis.AxisZoom
import Canon.Lemmas.CobordismGeneral.Sites.AxisBilin

/-!
# The fold along an axis made quadratic

Of a smooth family of functions with a fold along the axis of `p`, the restriction plus the Hessian
across the axis at the point of the axis below has the same restriction and a fold along the same
axis.

## Main definitions

* `TangleGeneral.Higher.axisForm p F`: half the Hessian across the axis on the axis.
* `TangleGeneral.Higher.axisQuadratic p F`: the restriction plus this form.

## Main results

* `TangleGeneral.Higher.isAxisFunction_axisQuadratic`: it has a fold along the axis.
-/

open Set Filter
open CobordismGeneral CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {N : ℕ} {p : Fin N}

section Fixed

variable {f g : (Fin N → ℝ) → ℝ}

/-- The derivative of a function along a line. -/
theorem hasDerivAt_line (hf : Differentiable ℝ f) (x v : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact HasFDerivAt.comp_hasDerivAt (l := f) 0 (by simpa using (hf x).hasFDerivAt) h

/-- The second derivative as the derivative of the first along a line. -/
theorem hasDerivAt_fderiv_line (hf : ContDiff ℝ 2 f) (x v w : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v) w) (fderiv ℝ (fderiv ℝ f) x v w) 0 := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0
    (HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) 0 (by simpa using (hd x).hasFDerivAt) h)

/-- A form varying along the axis added to a profile: its derivatives across the axis. -/
theorem fderiv_profileForm {μ : ℝ → ℝ} {A : ℝ → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ}
    (hμ : ContDiff ℝ 2 μ) (hA : ContDiff ℝ 2 A) (x : Fin N → ℝ) {v w : Fin N → ℝ} (hv : v p = 0)
    (hw : w p = 0) :
    fderiv ℝ (fun y ↦ μ (y p) + A (y p) y y) x v = A (x p) x v + A (x p) v x ∧
      fderiv ℝ (fderiv ℝ fun y ↦ μ (y p) + A (y p) y y) x v w =
        A (x p) v w + A (x p) w v := by
  have hp : ContDiff ℝ 2 fun y : Fin N → ℝ ↦ y p := contDiff_apply ℝ ℝ p
  have hF : ContDiff ℝ 2 fun y ↦ μ (y p) + A (y p) y y :=
    (hμ.comp hp).add (((hA.comp hp).clm_apply contDiff_id).clm_apply contDiff_id)
  have h₁ : ∀ y u, u p = 0 →
      fderiv ℝ (fun y ↦ μ (y p) + A (y p) y y) y u = A (y p) y u + A (y p) u y := fun y u hu ↦ by
    refine (hasDerivAt_line (hF.differentiable (by simp)) y u).unique ?_
    have e : (fun t : ℝ ↦ μ ((y + t • u) p) + A ((y + t • u) p) (y + t • u) (y + t • u)) =
        fun t ↦ μ (y p) + (A (y p) y y + t * (A (y p) y u + A (y p) u y) +
          t * t * A (y p) u u) := funext fun t ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, hu, map_add, map_smul,
        add_apply, smul_apply, smul_eq_mul]
      ring
    rw [e]
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const (A (y p) y u + A (y p) u y)).const_add
      (A (y p) y y)).add ((((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const
        (A (y p) u u)))).const_add (μ (y p))
  refine ⟨h₁ x v hv, (hasDerivAt_fderiv_line hF x v w).unique ?_⟩
  have e : (fun t : ℝ ↦ fderiv ℝ (fun y ↦ μ (y p) + A (y p) y y) (x + t • v) w) =
      fun t ↦ (A (x p) x w + A (x p) w x) + t * (A (x p) v w + A (x p) w v) := funext fun t ↦ by
    rw [h₁ _ w hw]
    simp only [Pi.add_apply, Pi.smul_apply, hv, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul]
    ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (A (x p) v w + A (x p) w v)).const_add
    (A (x p) x w + A (x p) w x)

end Fixed

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : (Fin N → ℝ) × P → ℝ}

/-- Half the Hessian across the axis at a point of the axis. -/
def axisForm (p : Fin N) (F : (Fin N → ℝ) × P → ℝ) (z : ℝ × P) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (fderiv ℝ (fderiv ℝ fun x ↦ F (x, z.2)) (Pi.single p z.1)).bilinearComp
    (axisCross p) (axisCross p)

/-- The restriction to the axis plus the form across it. -/
def axisQuadratic (p : Fin N) (F : (Fin N → ℝ) × P → ℝ) (q : (Fin N → ℝ) × P) : ℝ :=
  F (Pi.single p (q.1 p), q.2) + axisForm p F (q.1 p, q.2) q.1 q.1

variable (hF : ContDiff ℝ ∞ F)
include hF

/-- The point of the axis below a point, with the parameter, gives a smooth restriction. -/
theorem contDiff_comp_axisPoint (p : Fin N) :
    ContDiff ℝ ∞ fun q : (Fin N → ℝ) × P ↦ F (Pi.single p (q.1 p), q.2) :=
  hF.comp (((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp
    ((contDiff_apply ℝ ℝ p).comp contDiff_fst)).prodMk contDiff_snd)

/-- The form varies smoothly. -/
theorem contDiff_axisForm (p : Fin N) : ContDiff ℝ ∞ (axisForm p F) := by
  have h₁ : ContDiff ℝ ∞ fun z : (ℝ × P) × (Fin N → ℝ) ↦ fderiv ℝ (fun x ↦ F (x, z.1.2)) z.2 :=
    ContDiff.fderiv (f := fun (z : (ℝ × P) × (Fin N → ℝ)) x ↦ F (x, z.1.2))
      (hF.comp (contDiff_snd.prodMk (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))))
      contDiff_snd le_rfl
  have h₂ : ContDiff ℝ ∞ fun z : ℝ × P ↦
      fderiv ℝ (fderiv ℝ fun x ↦ F (x, z.2)) (Pi.single p z.1) :=
    ContDiff.fderiv (f := fun (z : ℝ × P) y ↦ fderiv ℝ (fun x ↦ F (x, z.2)) y) h₁
      ((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin N ↦ ℝ) ∞ p).comp contDiff_fst) le_rfl
  refine contDiff_clm_apply_iff.2 fun u ↦ contDiff_clm_apply_iff.2 fun v ↦ ?_
  simp only [axisForm, smul_apply, ContinuousLinearMap.bilinearComp_apply]
  exact ((h₂.clm_apply contDiff_const).clm_apply contDiff_const).const_smul (1 / 2 : ℝ)

/-- The end of the move is smooth. -/
theorem contDiff_axisQuadratic (p : Fin N) : ContDiff ℝ ∞ (axisQuadratic p F) :=
  (contDiff_comp_axisPoint hF p).add ((((contDiff_axisForm hF p).comp
    (((contDiff_apply ℝ ℝ p).comp contDiff_fst).prodMk contDiff_snd)).clm_apply
      contDiff_fst).clm_apply contDiff_fst)

/-- A member of the family is smooth. -/
theorem contDiff_height_slice (s : P) : ContDiff ℝ ∞ fun x ↦ F (x, s) :=
  hF.comp (contDiff_id.prodMk contDiff_const)

omit hF [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The end of the move has the old restriction. -/
theorem axisRestriction_axisQuadratic (s : P) :
    axisRestriction (fun y ↦ axisQuadratic p F (y, s)) p =
      axisRestriction (fun y ↦ F (y, s)) p := by
  funext X
  simp [axisRestriction, axisQuadratic, axisForm, axisCross_single]

/-- Its derivatives across the axis. -/
theorem fderiv_axisQuadratic (s : P) (x : Fin N → ℝ) {v w : Fin N → ℝ} (hv : v p = 0)
    (hw : w p = 0) :
    fderiv ℝ (fun y ↦ axisQuadratic p F (y, s)) x v =
        fderiv ℝ (fderiv ℝ fun y ↦ F (y, s)) (Pi.single p (x p)) (axisCross p x) v ∧
      fderiv ℝ (fderiv ℝ fun y ↦ axisQuadratic p F (y, s)) x v w =
        fderiv ℝ (fderiv ℝ fun y ↦ F (y, s)) (Pi.single p (x p)) v w := by
  have hμ : ContDiff ℝ 2 fun X : ℝ ↦ F (Pi.single p X, s) :=
    (contDiff_axisRestriction (p := p) (contDiff_height_slice hF s)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hA : ContDiff ℝ 2 fun X : ℝ ↦ axisForm p F (X, s) :=
    ((contDiff_axisForm hF p).comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hs := ((contDiff_height_slice hF s).contDiffAt (x := Pi.single p (x p))).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  obtain ⟨e₁, e₂⟩ := fderiv_profileForm hμ hA x hv hw
  refine ⟨e₁.trans ?_, e₂.trans ?_⟩
  · simp only [axisForm, smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul,
      axisCross_eq_self p hv, hs v (axisCross p x)]
    ring
  · simp only [axisForm, smul_apply, ContinuousLinearMap.bilinearComp_apply, smul_eq_mul,
      axisCross_eq_self p hv, axisCross_eq_self p hw, hs w v]
    ring

/-- **The end of the move has the fold.** -/
theorem isAxisFunction_axisQuadratic {s : P} (h : IsAxisFunction (fun y ↦ F (y, s)) p) :
    IsAxisFunction (fun y ↦ axisQuadratic p F (y, s)) p where
  neg x v hv hz := by
    rw [(fderiv_axisQuadratic hF s x (hz p le_rfl) (hz p le_rfl)).2]
    exact h.neg _ v hv hz
  pos x v hv hz := by
    rw [(fderiv_axisQuadratic hF s x (hz p le_rfl) (hz p le_rfl)).2]
    exact h.pos _ v hv hz
  axis X v hv := by
    rw [(fderiv_axisQuadratic hF s _ hv hv).1, axisCross_single, map_zero]
    rfl
  third X := by rw [axisRestriction_axisQuadratic]; exact h.third X

end TangleGeneral.Higher
