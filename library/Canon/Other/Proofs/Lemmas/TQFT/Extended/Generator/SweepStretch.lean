import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.SweepMap

/-!
# Stretched collars

The lengthening of a bordism, composed horizontally with the cylinder on another, is the sweep of a
stretch of the collar between them.

## Main results

* `TwoCell.isSweep_stretch`: lengthenings beside other bordisms are sweeps.
-/

open Set Filter Topology CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X Y Z : BordismPoints ε}

namespace TwoCell

/-- The lengthening of a bordism beside another is a sweep: it stretches the collar. -/
theorem isSweep_stretch {K K' : MooreBordism X Y} (h : K.toSubmanifold = K'.toSubmanifold)
    (hlen : K.length ≤ K'.length) (L : MooreBordism Y Z) :
    IsSweep (X := X) (Y := Z) (K := K.comp L) (K' := K'.comp L)
      (TwoCell.hcomp (ofShapeEq h) (𝟙 L)) := by
  set a := K.length
  set d := K'.length - a
  have hd : 0 ≤ d := sub_nonneg.2 hlen
  obtain ⟨δ, hδ, hCl, hCr⟩ := K.comp_agreeOn_left L
  obtain ⟨δ₁, hδ₁, -, hKY⟩ := K.exists_collar
  obtain ⟨δ₂, hδ₂, hL⟩ := (TwoBordism.id L).exists_leftOfCurve_shear
  set η := min δ (min δ₁ δ₂) / 3 with hηdef
  have hη : 0 < η ∧ 3 * η ≤ δ ∧ 3 * η ≤ δ₁ ∧ 3 * η ≤ δ₂ := by
    refine ⟨by positivity, ?_, ?_, ?_⟩ <;> rw [hηdef] <;>
      linarith [min_le_left δ (min δ₁ δ₂), min_le_right δ (min δ₁ δ₂), min_le_left δ₁ δ₂,
        min_le_right δ₁ δ₂]
  set ℓ : ℝ → ℝ := fun x ↦ a + Real.smoothTransition x * d with hℓdef
  have hnn : ∀ x, 0 ≤ Real.smoothTransition x * d := fun x ↦
    mul_nonneg (Real.smoothTransition.nonneg x) hd
  have hσ : ContDiff ℝ ∞ fun x ↦ Real.smoothTransition x * d :=
    Real.smoothTransition.contDiff.mul contDiff_const
  have hℓ : TwoBordism.IsProfile K K' ℓ := by
    refine ⟨contDiff_const.add hσ, fun x ↦ add_nonneg K.length_nonneg (hnn x), 1,
      fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp [hℓdef, a, Real.smoothTransition.zero_of_nonpos (show x ≤ 0 by linarith)]
    · simp [hℓdef, d, a, Real.smoothTransition.one_of_one_le hx]
  set S := (TwoBordism.id K).reshape rfl h
  have hsheetK : AgreeOn {q : SurfaceAmbient | a - δ₁ < q.2.1} K.toSubmanifold.cylinder Y.sheet :=
    (hKY.cylinder (isOpen_Ioi.prod isOpen_univ)).mono fun q hq ↦ ⟨trivial, hq, trivial⟩
  have hS : AgreeOn (rightOfCurve fun x ↦ ℓ x - η) S.toSubmanifold Y.sheet :=
    hsheetK.mono fun q (hq : a + _ - η < q.2.1) ↦
      show a - δ₁ < q.2.1 by linarith [hnn q.1]
  have hT : AgreeOn (leftOfCurve fun x ↦ ℓ x + η)
      ((TwoBordism.id L).toSubmanifold.shear ℓ hℓ.contDiff) Y.sheet :=
    (hL ℓ hℓ.contDiff).mono fun q (hq : q.2.1 < ℓ q.1 + η) ↦
      show q.2.1 < ℓ q.1 + δ₂ by linarith
  obtain ⟨U, hU₁, hU₂⟩ := TwoBordism.exists_glue_profile S (TwoBordism.id L) hℓ hη.1 hS hT
  obtain ⟨D, hD⟩ := exists_smoothTransition_deriv_le
  set g : ℝ × ℝ → ℝ := fun x ↦
    Real.smoothTransition x.1 * d * Real.smoothTransition ((x.2 - (a - η)) / η) with hgdef
  have hg : ContDiff ℝ ∞ g := (hσ.comp contDiff_fst).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_snd.sub contDiff_const).div_const η))
  have hgb : ∀ x, |g x| ≤ d := fun x ↦ by
    rw [hgdef, abs_of_nonneg (mul_nonneg (hnn _) (Real.smoothTransition.nonneg _))]
    exact (mul_le_of_le_one_right (hnn _) (Real.smoothTransition.le_one _)).trans
      (mul_le_of_le_one_left hd (Real.smoothTransition.le_one _))
  have hgd : ∀ x, -1 < fderiv ℝ g x (0, 1) := by
    rintro ⟨x, t⟩
    have h1 : HasDerivAt (fun t ↦ g (x, t)) (fderiv ℝ g (x, t) (0, 1)) t :=
      (hg.differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
    have h2 : HasDerivAt (fun t ↦ g (x, t))
        (Real.smoothTransition x * d * (deriv Real.smoothTransition ((t - (a - η)) / η) * (1 / η)))
        t :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp t
        (h := fun t ↦ (t - (a - η)) / η)
        (((hasDerivAt_id t).sub_const _).div_const η)).const_mul (Real.smoothTransition x * d)
    rw [h1.unique h2]
    exact neg_one_lt_zero.trans_le
      (mul_nonneg (hnn x) (mul_nonneg (hD _).1 (one_div_pos.2 hη.1).le))
  obtain ⟨θ, hθ, hθ', hdet, -, hθx⟩ := exists_shearDiffeo hg hgb hgd
  have hlow : ∀ x t, t ≤ a - η → θ (x, t) = (x, t) := fun x t ht ↦ by
    rw [hθx, hgdef]
    simp [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) hη.1.le)]
  have hhigh : ∀ x t, a ≤ t → θ (x, t) = (x, t + Real.smoothTransition x * d) := fun x t ht ↦ by
    rw [hθx, hgdef]
    simp [Real.smoothTransition.one_of_one_le
      ((one_le_div hη.1).2 (show η ≤ t - (a - η) by linarith))]
  have hlow' : ∀ x t, t ≤ a - η → θ.symm (x, t) = (x, t) := fun x t ht ↦ by
    conv_lhs => rw [← hlow x t ht, Homeomorph.symm_apply_apply]
  have hhigh' : ∀ x t, ℓ x ≤ t → θ.symm (x, t) = (x, t - Real.smoothTransition x * d) :=
    fun x t ht ↦ by
      rw [Homeomorph.symm_apply_eq, hhigh x _ (by simp only [hℓdef] at ht; linarith)]
      simp
  have hband : ∀ x t, a - 2 * η < t → t < ℓ x + η →
      a - δ₁ < (θ.symm (x, t)).2 ∧ (θ.symm (x, t)).2 < a + δ := by
    intro x t ht ht'
    have e := θ.apply_symm_apply (x, t)
    set w := θ.symm (x, t)
    have hw : w.1 = x := by rw [hθx] at e; exact (Prod.ext_iff.1 e).1
    constructor
    · by_contra hc
      rw [show w = (w.1, w.2) from rfl, hlow _ _ (by linarith)] at e
      linarith [(Prod.ext_iff.1 e).2]
    · by_contra hc
      rw [show w = (w.1, w.2) from rfl, hhigh _ _ (by linarith)] at e
      have e' := (Prod.ext_iff.1 e).2
      rw [hw] at e'
      simp only [hℓdef] at ht' e'
      linarith
  set C := (K.comp L).toSubmanifold.cylinder
  set E := planeProd BordismAmbient θ
  have hE := contDiff_planeProd (V := BordismAmbient) hθ
  have hE' := contDiff_planeProd_symm (V := BordismAmbient) hθ'
  have hUV : U.toSubmanifold = C.transport E hE hE' := by
    have hC₁ : AgreeOn {q : SurfaceAmbient | q.2.1 < a + δ} C K.toSubmanifold.cylinder :=
      (hCl.cylinder (isOpen_Iio.prod isOpen_univ)).mono fun q hq ↦ ⟨trivial, hq, trivial⟩
    have hC₂ : AgreeOn {q : SurfaceAmbient | a - δ < q.2.1} C
        (L.toSubmanifold.cylinder.shear (fun _ ↦ a) contDiff_const) := by
      rw [shear_cylinder_const]
      exact (hCr.cylinder (isOpen_Ioi.prod isOpen_univ)).mono fun q hq ↦ ⟨trivial, hq, trivial⟩
    have hO₁ : IsOpen {q : SurfaceAmbient | q.2.1 < a - η} :=
      isOpen_lt continuous_snd.fst continuous_const
    have hO₃ : IsOpen {q : SurfaceAmbient | ℓ q.1 < q.2.1} :=
      isOpen_rightOfCurve hℓ.contDiff.continuous
    have h₁ : AgreeOn {q : SurfaceAmbient | q.2.1 < a - η} U.toSubmanifold
        (C.transport E hE hE') := by
      intro q (hq : q.2.1 < a - η)
      have e := hU₁ q (show q.2.1 < ℓ q.1 + η by simp only [hℓdef]; linarith [hnn q.1])
      have e' := agreeOn_transport_self hE hE' C hO₁ (fun r hr ↦ by
        show planeProd _ θ.symm r = r
        rw [planeProd_apply, hlow' _ _ (le_of_lt hr)]) q hq
      have e'' := hC₁ q (show q.2.1 < a + δ by linarith)
      exact ⟨(e.1.trans e''.1.symm).trans e'.1.symm,
        fun v c ↦ ((e.2 v c).trans (e''.2 v c).symm).trans (e'.2 v c).symm⟩
    have h₂ : AgreeOn {q : SurfaceAmbient | a - 2 * η < q.2.1 ∧ q.2.1 < ℓ q.1 + η} U.toSubmanifold
        (C.transport E hE hE') := by
      intro q hq
      have e := hU₁ q hq.2
      have e' := hsheetK q (show a - δ₁ < q.2.1 by linarith [hq.1])
      have hCY : AgreeOn {q : SurfaceAmbient | a - δ₁ < q.2.1 ∧ q.2.1 < a + δ} C Y.sheet :=
        (hC₁.mono fun _ h ↦ h.2).trans (hsheetK.mono fun _ h ↦ h.1)
      have e'' := hCY.transport E hE hE' q (by
        rw [mem_preimage, planeProd_symm, planeProd_apply]
        exact hband _ _ hq.1 hq.2)
      rw [BordismPoints.sheet, transport_planeProd_sheet _ hθ hθ' hdet] at e''
      exact ⟨(e.1.trans e'.1).trans e''.1.symm,
        fun v c ↦ ((e.2 v c).trans (e'.2 v c)).trans (e''.2 v c).symm⟩
    have h₃ : AgreeOn {q : SurfaceAmbient | ℓ q.1 < q.2.1} U.toSubmanifold
        (C.transport E hE hE') := by
      intro q (hq : ℓ q.1 < q.2.1)
      have e := hU₂ q (show ℓ q.1 - η < q.2.1 by linarith)
      have e' : AgreeOn {q : SurfaceAmbient | ℓ q.1 < q.2.1} (C.transport E hE hE')
          (C.shear _ hσ) :=
        agreeOn_transport_congr _ _ _ C _ _ _ hO₃ fun r hr ↦ by
          rw [planeProd_symm, planeProd_apply, planeProd_symm, planeProd_apply,
            hhigh' _ _ (le_of_lt hr)]
          simp [timeShearPlane]
      have e'' := (AgreeOn.shear _ hC₂ hσ) q (show a - δ < q.2.1 - _ by
        simp only [hℓdef] at hq; linarith)
      rw [shear_shear _ contDiff_const hσ (hσ.add contDiff_const)] at e''
      have e₃ := L.toSubmanifold.cylinder.shear_congr hℓ.contDiff (hσ.add contDiff_const)
        fun x ↦ add_comm a (Real.smoothTransition x * d)
      change _ ∧ _ at e
      rw [show (TwoBordism.id L).toSubmanifold.shear ℓ hℓ.contDiff = _ from e₃] at e
      exact ⟨(e.1.trans e''.1.symm).trans (e' q hq).1.symm,
        fun v c ↦ ((e.2 v c).trans (e''.2 v c).symm).trans ((e' q hq).2 v c).symm⟩
    refine eq_of_agreeOn_univ fun q _ ↦ ?_
    rcases lt_or_ge q.2.1 (a - η) with hq | hq
    · exact h₁ q hq
    rcases lt_or_ge (ℓ q.1) q.2.1 with hq' | hq'
    · exact h₃ q hq'
    · exact h₂ q ⟨by linarith, by linarith⟩
  have hU : TwoBordism.IsHorizComp S (TwoBordism.id L) U := ⟨ℓ, hℓ, η, hη.1, hS, hT, hU₁, hU₂⟩
  rw [show ofShapeEq h = TwoCell.mk S from rfl,
    show (𝟙 L : L ⟶ L) = TwoCell.mk (TwoBordism.id L) from rfl, TwoCell.hcomp_mk hU]
  have hF : IsSignedMap E C U.toSubmanifold := hUV ▸ isSignedMap_map _ _
  have hG : IsSignedMap E.symm U.toSubmanifold C := hUV ▸ isSignedMap_map_inv _ _
  refine isSweep_of_hasBoundary (F := E) (G := E.symm)
    (a := fun p ↦ ((θ (1, p.1)).2, p.2)) (b := fun p ↦ ((θ.symm (1, p.1)).2, p.2))
    hF hG (fun q _ ↦ E.symm_apply_apply q) (fun q _ ↦ E.apply_symm_apply q) ?_ ?_
    ⟨0, fun _ _ _ ↦ rfl⟩
  · refine ⟨⟨0, fun q hq ↦ ?_⟩, ⟨1, fun q hq ↦ ?_⟩, ⟨0, fun q _ _ ↦ ?_⟩, fun R ↦
      ⟨|a| + η + |R|, fun q hq ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩⟩⟩
    · show planeProd _ θ q = _
      rw [planeProd_apply, hθx, hgdef]
      simp [Real.smoothTransition.zero_of_nonpos (le_of_lt (show q.1 < 0 from hq.2)), Prod.map]
    · show planeProd _ θ q = _
      rw [planeProd_apply]
      simp only [Prod.map, id, hθx, hgdef]
      simp [Real.smoothTransition.one_of_one_le (le_of_lt (show (1 : ℝ) < q.1 from hq.2))]
    · show (planeProd _ θ q).1 = _
      rw [planeProd_apply, hθx]
    all_goals
      have h1 := le_abs_self a
      have h2 := neg_abs_le a
      have h3 := abs_nonneg R
      have h4 := le_abs_self R
      have h5 := hη.1
      have hE1 : ∀ r : SurfaceAmbient, E r = _ := fun r ↦ planeProd_apply θ r
    · refine ⟨?_, fun x hx ↦ ?_⟩
      · show R < (E q).2.1
        rw [hE1, hhigh _ _ (by linarith)]
        show R < q.2.1 + _
        linarith [hnn q.1]
      · rw [hE1, hE1, hhigh _ _ (by simp; linarith), hhigh _ _ (by linarith)]
        simp [add_right_comm]
    · refine ⟨?_, fun x hx ↦ ?_⟩
      · show (E q).2.1 < -R
        rw [hE1, hlow _ _ (by linarith)]
        show q.2.1 < -R
        linarith
      · rw [hE1, hE1, hlow _ _ (by simp; linarith), hlow _ _ (by linarith)]
  · have hG1 : ∀ r : SurfaceAmbient, E.symm r = _ := fun r ↦ planeProd_apply θ.symm r
    have hfst : ∀ x t, (θ.symm (x, t)).1 = x := fun x t ↦ by
      conv_rhs => rw [show x = (θ (θ.symm (x, t))).1 by rw [Homeomorph.apply_symm_apply], hθx]
    refine ⟨⟨0, fun q hq ↦ ?_⟩, ⟨1, fun q hq ↦ ?_⟩, ⟨0, fun q _ _ ↦ ?_⟩, fun R ↦
      ⟨|a| + η + |R| + d, fun q hq ↦ ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩⟩⟩
    · have e : θ.symm (q.1, q.2.1) = (q.1, q.2.1) := by
        rw [Homeomorph.symm_apply_eq, hθx, hgdef]
        simp [Real.smoothTransition.zero_of_nonpos (le_of_lt (show q.1 < 0 from hq.2))]
      rw [hG1, e]
      rfl
    · have e : θ.symm (q.1, q.2.1) = (q.1, (θ.symm (1, q.2.1)).2) := by
        have e' := θ.apply_symm_apply (1, q.2.1)
        rw [Homeomorph.symm_apply_eq, hθx]
        rw [hθx] at e'
        simp only [hgdef, hfst, Real.smoothTransition.one,
          Real.smoothTransition.one_of_one_le (le_of_lt (show (1 : ℝ) < q.1 from hq.2))] at e' ⊢
        exact Prod.ext rfl (Prod.ext_iff.1 e').2.symm
      rw [hG1, e]
      rfl
    · rw [hG1, hfst]
    all_goals
      have h1 := le_abs_self a
      have h2 := neg_abs_le a
      have h3 := abs_nonneg R
      have h4 := le_abs_self R
      have h5 := hη.1
      have h6 : ∀ x, Real.smoothTransition x * d ≤ d := fun x ↦
        mul_le_of_le_one_left hd (Real.smoothTransition.le_one x)
    · refine ⟨?_, fun x hx ↦ ?_⟩
      · show R < (E.symm q).2.1
        rw [hG1, hhigh' _ _ (by simp only [hℓdef]; linarith [h6 q.1])]
        show R < q.2.1 - _
        linarith [h6 q.1]
      · rw [hG1, hG1, hhigh' _ _ (by simp [hℓdef]; linarith [h6 q.1]),
          hhigh' _ _ (by simp only [hℓdef]; linarith [h6 q.1])]
        simp [sub_add_eq_add_sub]
    · refine ⟨?_, fun x hx ↦ ?_⟩
      · show (E.symm q).2.1 < -R
        rw [hG1, hlow' _ _ (by linarith)]
        show q.2.1 < -R
        linarith
      · rw [hG1, hG1, hlow' _ _ (by simp; linarith), hlow' _ _ (by linarith)]

end TwoCell

end Canon
