import Canon.Other.Proofs.Lemmas.Skein.GenericProjection.Sard
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# General position of a segment in the plane

A smooth path in the plane is perturbed inside an open interval by quadratic polynomials times a
bump. Almost all of the perturbed paths are immersed there, avoid a countable set of points, meet
countably many given smooth curves and themselves transversely, and have no triple points, by
parametric transversality.
-/

noncomputable section

open MeasureTheory Set Filter Function Module
open scoped ContDiff Topology

namespace Canon.MarkedSurface

open Skein

/-- A bump that is positive exactly on an open interval. -/
def segmentBump (a b t : ℝ) : ℝ := expNegInvGlue (t - a) * expNegInvGlue (b - t)

lemma contDiff_segmentBump (a b : ℝ) : ContDiff ℝ ∞ (segmentBump a b) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma segmentBump_pos {a b t : ℝ} (h : t ∈ Ioo a b) : 0 < segmentBump a b t :=
  mul_pos (expNegInvGlue.pos_of_pos (sub_pos.2 h.1)) (expNegInvGlue.pos_of_pos (sub_pos.2 h.2))

lemma segmentBump_eq_zero {a b t : ℝ} (h : t ∉ Ioo a b) : segmentBump a b t = 0 := by
  rcases not_and_or.1 h with h | h
  · simp [segmentBump, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h))]
  · simp [segmentBump, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h))]

/-- The path with a quadratic perturbation inside an interval. -/
def perturbedPath (a b : ℝ) (q : ℝ → EuclideanSpace ℝ (Fin 2))
    (θ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  q t + segmentBump a b t • (θ 0 + t • θ 1 + t ^ 2 • θ 2)

variable {a b : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 2)}

lemma perturbedPath_of_notMem (θ : Fin 3 → EuclideanSpace ℝ (Fin 2)) {t : ℝ} (h : t ∉ Ioo a b) :
    perturbedPath a b q θ t = q t := by
  simp [perturbedPath, segmentBump_eq_zero h]

lemma perturbedPath_add_smul (θ δ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    perturbedPath a b q (θ + r • δ) t = perturbedPath a b q θ t +
      r • (segmentBump a b t • (δ 0 + t • δ 1 + t ^ 2 • δ 2)) := by
  simp only [perturbedPath, Pi.add_apply, Pi.smul_apply]
  module

lemma contDiff_perturbedPath (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun w : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × ℝ =>
      perturbedPath a b q w.1 w.2 := by
  have hθ : ∀ k : Fin 3,
      ContDiff ℝ ∞ fun w : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × ℝ => w.1 k :=
    fun k => (contDiff_apply ℝ _ k).comp contDiff_fst
  exact (hq.comp contDiff_snd).add (((contDiff_segmentBump a b).comp contDiff_snd).smul
    (((hθ 0).add (contDiff_snd.smul (hθ 1))).add ((contDiff_snd.pow 2).smul (hθ 2))))

lemma contDiff_perturbedPath_right (hq : ContDiff ℝ ∞ q)
    (θ : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (perturbedPath a b q θ) :=
  (contDiff_perturbedPath hq).comp (contDiff_const.prodMk contDiff_id)

/-- A perturbation takes any two values at two parameters inside the interval and vanishes at a
third parameter. -/
lemma exists_perturbation_eq {s t u : ℝ} (hs : s ∈ Ioo a b) (hst : s ≠ t) (hsu : s ≠ u)
    (v w : EuclideanSpace ℝ (Fin 2)) (ht : t ∈ Ioo a b ∨ w = 0) (htu : t ≠ u) :
    ∃ δ : Fin 3 → EuclideanSpace ℝ (Fin 2),
      segmentBump a b s • (δ 0 + s • δ 1 + s ^ 2 • δ 2) = v ∧
      segmentBump a b t • (δ 0 + t • δ 1 + t ^ 2 • δ 2) = w ∧
      δ 0 + u • δ 1 + u ^ 2 • δ 2 = 0 := by
  set v' := (segmentBump a b s * ((s - t) * (s - u)))⁻¹ • v with hv
  set w' := (segmentBump a b t * ((t - s) * (t - u)))⁻¹ • w with hw
  refine ⟨![(t * u) • v' + (s * u) • w', -(t + u) • v' + -(s + u) • w', v' + w'], ?_, ?_, ?_⟩
  · have he : (segmentBump a b s * ((s - t) * (s - u))) • v' = v := by
      rw [hv, smul_smul, mul_inv_cancel₀ (mul_ne_zero (segmentBump_pos hs).ne'
        (mul_ne_zero (sub_ne_zero.2 hst) (sub_ne_zero.2 hsu))), one_smul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← he]
    module
  · have he : (segmentBump a b t * ((t - s) * (t - u))) • w' = w := by
      rcases ht with ht | ht
      · rw [hw, smul_smul, mul_inv_cancel₀ (mul_ne_zero (segmentBump_pos ht).ne'
          (mul_ne_zero (sub_ne_zero.2 hst.symm) (sub_ne_zero.2 htu))), one_smul]
      · simp [hw, ht]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← he]
    module
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module

/-- The derivative along the parameters is onto when affine lines of parameters give every
direction. -/
lemma surjective_comp_inl {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : P × X → Y} {w : P × X} (hΦ : DifferentiableAt ℝ Φ w)
    (h : ∀ y, ∃ δ, ∀ r : ℝ, Φ (w.1 + r • δ, w.2) = Φ w + r • y) :
    Surjective ((fderiv ℝ Φ w).comp (ContinuousLinearMap.inl ℝ P X)) := fun y => by
  obtain ⟨δ, hδ⟩ := h y
  refine ⟨δ, ?_⟩
  have ha : HasDerivAt (fun r : ℝ => w.1 + r • δ) δ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add w.1
  have h1 : HasDerivAt (fun r : ℝ => (w.1 + r • δ, w.2)) (δ, (0 : X)) 0 :=
    HasDerivAt.prodMk ha (hasDerivAt_const (0 : ℝ) w.2)
  have h2 := hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have h3 : HasDerivAt (fun r : ℝ => Φ w + r • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add (Φ w)
  exact h2.unique (h3.congr_of_eventuallyEq (.of_forall hδ))

/-- The derivative in the other variables is computed along lines. -/
lemma fderiv_apply_inr_eq {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Φ : P × X → Y} {w : P × X} (hΦ : DifferentiableAt ℝ Φ w) {x : X} {y : Y}
    (h : HasDerivAt (fun r : ℝ => Φ (w.1, w.2 + r • x)) y 0) :
    (fderiv ℝ Φ w).comp (ContinuousLinearMap.inr ℝ P X) x = y := by
  have ha : HasDerivAt (fun r : ℝ => w.2 + r • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add w.2
  have h1 : HasDerivAt (fun r : ℝ => (w.1, w.2 + r • x)) ((0 : P), x) 0 :=
    HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) w.1) ha
  exact (hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)).unique h

/-- Two velocities whose difference map is onto the plane are independent. -/
lemma linearIndependent_of_surjective {D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hD : Surjective D) {v w : EuclideanSpace ℝ (Fin 2)} (hv : D (1, 0) = v)
    (hw : D (0, 1) = -w) : LinearIndependent ℝ ![v, w] := by
  have hinj : Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) (by simp)).2 hD
  refine LinearIndependent.pair_iff.2 fun c d hcd => ?_
  have : D (c, -d) = 0 := by
    rw [show ((c, -d) : ℝ × ℝ) = c • ((1 : ℝ), (0 : ℝ)) + (-d) • ((0 : ℝ), (1 : ℝ)) by simp,
      map_add, map_smul, map_smul, hv, hw, smul_neg, neg_smul, neg_neg, hcd]
  simpa using (injective_iff_map_eq_zero D).1 hinj _ this

variable (μ : Measure (Fin 3 → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure]

/-- Almost all perturbations are immersed inside the interval. -/
lemma null_setOf_deriv_eq_zero (hq : ContDiff ℝ ∞ q) :
    μ {θ | ∃ s ∈ Ioo a b, deriv (perturbedPath a b q θ) s = 0} = 0 := by
  set Φ : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun w => deriv (perturbedPath a b q w.1) w.2
  have hF := contDiff_perturbedPath (a := a) (b := b) hq
  have hΦe : Φ = fun w => fderiv ℝ
      (fun w : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × ℝ => perturbedPath a b q w.1 w.2) w (0, 1) := by
    funext w
    exact (((hF.differentiable (by simp)) w).hasFDerivAt.comp_hasDerivAt w.2
      (f := fun r : ℝ => (w.1, r))
        (HasDerivAt.prodMk (hasDerivAt_const w.2 w.1) (hasDerivAt_id' w.2))).deriv
  have hΦ : ContDiff ℝ 1 Φ := hΦe ▸
    ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).of_le (by simp)
  refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ)
    (s := univ ×ˢ Ioo a b) (by simp) (fun w _ _ => hΦ.contDiffAt) fun w hw _ => ?_)
  · rintro θ ⟨s, hs, h0⟩
    refine ⟨s, ⟨trivial, hs⟩, h0, fun h => ?_⟩
    have := LinearMap.finrank_le_finrank_of_surjective
      (f := ((fderiv ℝ Φ (θ, s)).comp (ContinuousLinearMap.inr ℝ _ ℝ)).toLinearMap) h
    simp at this
  · refine surjective_comp_inl (hΦ.differentiable one_ne_zero w) fun y => ?_
    have hs := (segmentBump_pos hw.2).ne'
    set y' := (segmentBump a b w.2)⁻¹ • y with hy'
    refine ⟨![-w.2 • y', y', 0], fun r => ?_⟩
    show deriv (perturbedPath a b q (w.1 + r • _)) w.2 = _
    have hline : HasDerivAt (fun t => segmentBump a b t • ((t - w.2) • y')) y w.2 := by
      have := (((contDiff_segmentBump a b).differentiable (by simp)) w.2).hasDerivAt.smul
        (((hasDerivAt_id w.2).sub_const w.2).smul_const y')
      simpa [hy', smul_smul, mul_inv_cancel₀ hs, Pi.smul_def'] using this
    have hd := ((contDiff_perturbedPath_right (a := a) (b := b) hq w.1).differentiable
      (by simp) w.2).hasDerivAt.add (hline.const_smul r)
    refine (hd.congr_of_eventuallyEq (.of_forall fun t => ?_)).deriv
    simp only [Pi.add_apply, Pi.smul_apply, perturbedPath_add_smul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    module

/-- Almost all perturbations avoid a given point inside the interval. -/
lemma null_setOf_eq_point (hq : ContDiff ℝ ∞ q) (x : EuclideanSpace ℝ (Fin 2)) :
    μ {θ | ∃ s ∈ Ioo a b, perturbedPath a b q θ s = x} = 0 := by
  set Φ : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun w => perturbedPath a b q w.1 w.2 - x
  have hΦ : ContDiff ℝ ∞ Φ := (contDiff_perturbedPath hq).sub contDiff_const
  refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ)
    (s := univ ×ˢ Ioo a b) (by simp) (fun w _ _ => hΦ.contDiffAt.of_le (by simp)) fun w hw _ => ?_)
  · rintro θ ⟨s, hs, h0⟩
    refine ⟨s, ⟨trivial, hs⟩, sub_eq_zero.2 h0, fun h => ?_⟩
    have := LinearMap.finrank_le_finrank_of_surjective
      (f := ((fderiv ℝ Φ (θ, s)).comp (ContinuousLinearMap.inr ℝ _ ℝ)).toLinearMap) h
    simp at this
  · refine surjective_comp_inl (hΦ.differentiable (by simp) w) fun y => ?_
    refine ⟨![(segmentBump a b w.2)⁻¹ • y, 0, 0], fun r => ?_⟩
    simp only [Φ, perturbedPath_add_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_zero, add_zero, smul_inv_smul₀ (segmentBump_pos hw.2).ne']
    abel_nf

/-- Almost all perturbations meet a given curve transversely inside the interval. -/
lemma null_setOf_tangent_curve (hq : ContDiff ℝ ∞ q) {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {J : Set ℝ} (hJ : IsOpen J) (hg : ContDiffOn ℝ ∞ g J) :
    μ {θ | ∃ s ∈ Ioo a b, ∃ u ∈ J, perturbedPath a b q θ s = g u ∧
      ¬LinearIndependent ℝ ![deriv (perturbedPath a b q θ) s, deriv g u]} = 0 := by
  set Φ : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun w => perturbedPath a b q w.1 w.2.1 - g w.2.2
  have hΦ : ∀ w, w.2.2 ∈ J → ContDiffAt ℝ ∞ Φ w := fun w hw =>
    ((contDiff_perturbedPath hq).comp (contDiff_fst.prodMk contDiff_snd.fst)).contDiffAt.sub
      ((hg.contDiffAt (hJ.mem_nhds hw)).comp w contDiff_snd.snd.contDiffAt)
  refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ)
    (s := univ ×ˢ (Ioo a b ×ˢ J)) (by simp) (fun w hw _ => (hΦ w hw.2.2).of_le (by simp))
    fun w hw _ => ?_)
  · rintro θ ⟨s, hs, u, hu, h0, hli⟩
    refine ⟨(s, u), ⟨trivial, hs, hu⟩, sub_eq_zero.2 h0, fun h => hli ?_⟩
    have hd := (hΦ (θ, s, u) hu).differentiableAt (by simp)
    refine linearIndependent_of_surjective h (fderiv_apply_inr_eq hd ?_)
      (fderiv_apply_inr_eq hd ?_)
    · have := ((contDiff_perturbedPath_right (a := a) (b := b) hq θ).differentiable
        (by simp) s).hasDerivAt
      simpa [Φ] using (HasDerivAt.scomp_of_eq (0 : ℝ) this ((hasDerivAt_id (0 : ℝ)).const_add s)
        (by simp)).sub_const (g u)
    · have := ((hg.contDiffAt (hJ.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
      simpa [Φ] using (HasDerivAt.scomp_of_eq (0 : ℝ) this ((hasDerivAt_id (0 : ℝ)).const_add u)
        (by simp)).const_sub (perturbedPath a b q θ s)
  · refine surjective_comp_inl ((hΦ w hw.2.2).differentiableAt (by simp)) fun y => ?_
    refine ⟨![(segmentBump a b w.2.1)⁻¹ • y, 0, 0], fun r => ?_⟩
    simp only [Φ, perturbedPath_add_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_zero, add_zero, smul_inv_smul₀ (segmentBump_pos hw.2.1).ne']
    abel_nf

/-- Almost all perturbations cross themselves transversely at the parameters inside the
interval. -/
lemma null_setOf_tangent_self (hq : ContDiff ℝ ∞ q) :
    μ {θ | ∃ s ∈ Ioo a b, ∃ t, t ≠ s ∧ perturbedPath a b q θ s = perturbedPath a b q θ t ∧
      ¬LinearIndependent ℝ ![deriv (perturbedPath a b q θ) s,
        deriv (perturbedPath a b q θ) t]} = 0 := by
  set Φ : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun w => perturbedPath a b q w.1 w.2.1 - perturbedPath a b q w.1 w.2.2
  have hΦ : ContDiff ℝ ∞ Φ :=
    ((contDiff_perturbedPath hq).comp (contDiff_fst.prodMk contDiff_snd.fst)).sub
      ((contDiff_perturbedPath hq).comp (contDiff_fst.prodMk contDiff_snd.snd))
  refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ)
    (s := univ ×ˢ {x : ℝ × ℝ | x.1 ∈ Ioo a b ∧ x.2 ≠ x.1}) (by simp)
    (fun w _ _ => hΦ.contDiffAt.of_le (by simp)) fun w hw _ => ?_)
  · rintro θ ⟨s, hs, t, ht, h0, hli⟩
    refine ⟨(s, t), ⟨trivial, hs, ht⟩, sub_eq_zero.2 h0, fun h => hli ?_⟩
    have hd := hΦ.differentiable (by simp) (θ, s, t)
    have hp := fun x => ((contDiff_perturbedPath_right (a := a) (b := b) hq θ).differentiable
      (by simp) x).hasDerivAt
    refine linearIndependent_of_surjective h (fderiv_apply_inr_eq hd ?_)
      (fderiv_apply_inr_eq hd ?_)
    · simpa [Φ] using (HasDerivAt.scomp_of_eq (0 : ℝ) (hp s) ((hasDerivAt_id (0 : ℝ)).const_add s)
        (by simp)).sub_const (perturbedPath a b q θ t)
    · simpa [Φ] using (HasDerivAt.scomp_of_eq (0 : ℝ) (hp t) ((hasDerivAt_id (0 : ℝ)).const_add t)
        (by simp)).const_sub (perturbedPath a b q θ s)
  · refine surjective_comp_inl (hΦ.differentiable (by simp) w) fun y => ?_
    obtain ⟨u, hsu, htu⟩ : ∃ u, w.2.1 ≠ u ∧ w.2.2 ≠ u :=
      ⟨max w.2.1 w.2.2 + 1, by linarith [le_max_left w.2.1 w.2.2] |> ne_of_lt,
        by linarith [le_max_right w.2.1 w.2.2] |> ne_of_lt⟩
    obtain ⟨δ, h1, h2, -⟩ := exists_perturbation_eq (u := u) hw.2.1 hw.2.2.symm hsu y 0
      (.inr rfl) htu
    refine ⟨δ, fun r => ?_⟩
    simp only [Φ, perturbedPath_add_smul, h1, h2, smul_zero, add_zero]
    abel_nf

/-- Almost all perturbations have no triple point with two parameters inside the interval. -/
lemma null_setOf_triple (hq : ContDiff ℝ ∞ q) :
    μ {θ | ∃ s ∈ Ioo a b, ∃ t ∈ Ioo a b, ∃ u, t ≠ s ∧ u ≠ s ∧ u ≠ t ∧
      perturbedPath a b q θ s = perturbedPath a b q θ u ∧
      perturbedPath a b q θ t = perturbedPath a b q θ u} = 0 := by
  set Φ : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ × ℝ →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun w => (perturbedPath a b q w.1 w.2.1 - perturbedPath a b q w.1 w.2.2.2,
      perturbedPath a b q w.1 w.2.2.1 - perturbedPath a b q w.1 w.2.2.2)
  have hp := contDiff_perturbedPath (a := a) (b := b) hq
  have hΦ : ContDiff ℝ ∞ Φ :=
    ((hp.comp (contDiff_fst.prodMk contDiff_snd.fst)).sub
      (hp.comp (contDiff_fst.prodMk contDiff_snd.snd.snd))).prodMk
    ((hp.comp (contDiff_fst.prodMk contDiff_snd.snd.fst)).sub
      (hp.comp (contDiff_fst.prodMk contDiff_snd.snd.snd)))
  refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ)
    (s := univ ×ˢ {x : ℝ × ℝ × ℝ | x.1 ∈ Ioo a b ∧ x.2.1 ∈ Ioo a b ∧ x.2.1 ≠ x.1 ∧ x.2.2 ≠ x.1 ∧
      x.2.2 ≠ x.2.1}) (by simp) (fun w _ _ => hΦ.contDiffAt.of_le (by simp)) fun w hw _ => ?_)
  · rintro θ ⟨s, hs, t, ht, u, h1, h2, h3, e1, e2⟩
    refine ⟨(s, t, u), ⟨trivial, hs, ht, h1, h2, h3⟩,
      Prod.ext (sub_eq_zero.2 e1) (sub_eq_zero.2 e2), fun h => ?_⟩
    have := LinearMap.finrank_le_finrank_of_surjective
      (f := ((fderiv ℝ Φ (θ, s, t, u)).comp (ContinuousLinearMap.inr ℝ _ _)).toLinearMap) h
    simp at this
  · obtain ⟨-, hs, ht, h1, h2, h3⟩ := hw
    refine surjective_comp_inl (hΦ.differentiable (by simp) w) fun y => ?_
    obtain ⟨δ, e1, e2, e3⟩ := exists_perturbation_eq hs h1.symm h2.symm y.1 y.2 (.inl ht) h3.symm
    refine ⟨δ, fun r => ?_⟩
    simp only [Φ, perturbedPath_add_smul, e1, e2, e3, smul_zero, add_zero, Prod.smul_def,
      Prod.mk_add_mk]
    ext1 <;> abel_nf

/-- Almost all perturbations have no self-crossing inside the interval on a given curve. -/
lemma null_setOf_crossing_on_curve (hq : ContDiff ℝ ∞ q) {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {J : Set ℝ} (hJ : IsOpen J) (hg : ContDiffOn ℝ ∞ g J) :
    μ {θ | ∃ s ∈ Ioo a b, ∃ t ∈ Ioo a b, ∃ u ∈ J, t ≠ s ∧
      perturbedPath a b q θ s = g u ∧ perturbedPath a b q θ t = g u} = 0 := by
  set Φ : (Fin 3 → EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ × ℝ →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun w => (perturbedPath a b q w.1 w.2.1 - g w.2.2.2,
      perturbedPath a b q w.1 w.2.2.1 - g w.2.2.2)
  have hp := contDiff_perturbedPath (a := a) (b := b) hq
  have hΦ : ∀ w, w.2.2.2 ∈ J → ContDiffAt ℝ ∞ Φ w := fun w hw =>
    have h := (hg.contDiffAt (hJ.mem_nhds hw)).comp w contDiff_snd.snd.snd.contDiffAt
    (((hp.comp (contDiff_fst.prodMk contDiff_snd.fst)).contDiffAt).sub h).prodMk
      (((hp.comp (contDiff_fst.prodMk contDiff_snd.snd.fst)).contDiffAt).sub h)
  refine measure_mono_null ?_ (null_setOf_exists_not_surjective μ (Φ := Φ)
    (s := univ ×ˢ {x : ℝ × ℝ × ℝ | x.1 ∈ Ioo a b ∧ x.2.1 ∈ Ioo a b ∧ x.2.1 ≠ x.1 ∧ x.2.2 ∈ J})
    (by simp) (fun w hw _ => (hΦ w hw.2.2.2.2).of_le (by simp)) fun w hw _ => ?_)
  · rintro θ ⟨s, hs, t, ht, u, hu, h1, e1, e2⟩
    refine ⟨(s, t, u), ⟨trivial, hs, ht, h1, hu⟩,
      Prod.ext (sub_eq_zero.2 e1) (sub_eq_zero.2 e2), fun h => ?_⟩
    have := LinearMap.finrank_le_finrank_of_surjective
      (f := ((fderiv ℝ Φ (θ, s, t, u)).comp (ContinuousLinearMap.inr ℝ _ _)).toLinearMap) h
    simp at this
  · obtain ⟨-, hs, ht, h1, hu⟩ := hw
    refine surjective_comp_inl ((hΦ w hu).differentiableAt (by simp)) fun y => ?_
    obtain ⟨v, hsv, htv⟩ : ∃ v, w.2.1 ≠ v ∧ w.2.2.1 ≠ v :=
      ⟨b + 1, (by linarith [hs.2] : w.2.1 < b + 1).ne, (by linarith [ht.2] : w.2.2.1 < b + 1).ne⟩
    obtain ⟨δ, e1, e2, -⟩ := exists_perturbation_eq hs h1.symm hsv y.1 y.2 (.inl ht) htv
    refine ⟨δ, fun r => ?_⟩
    simp only [Φ, perturbedPath_add_smul, e1, e2, Prod.smul_def, Prod.mk_add_mk]
    ext1 <;> abel_nf

/-- Almost all perturbations of a smooth path are immersed inside the interval, avoid a countable
set of points, meet countably many given smooth curves and themselves transversely there, and have
no triple points there. -/
theorem ae_generic_perturbedPath (hq : ContDiff ℝ ∞ q)
    {ι : Type*} [Countable ι] {g : ι → ℝ → EuclideanSpace ℝ (Fin 2)} {J : ι → Set ℝ}
    (hJ : ∀ k, IsOpen (J k)) (hg : ∀ k, ContDiffOn ℝ ∞ (g k) (J k))
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : P.Countable) :
    ∀ᵐ θ ∂μ, ∀ s ∈ Ioo a b, deriv (perturbedPath a b q θ) s ≠ 0 ∧ perturbedPath a b q θ s ∉ P ∧
      (∀ k, ∀ u ∈ J k, perturbedPath a b q θ s = g k u →
        LinearIndependent ℝ ![deriv (perturbedPath a b q θ) s, deriv (g k) u]) ∧
      (∀ t, t ≠ s → perturbedPath a b q θ s = perturbedPath a b q θ t →
        LinearIndependent ℝ ![deriv (perturbedPath a b q θ) s, deriv (perturbedPath a b q θ) t]) ∧
      ∀ t ∈ Ioo a b, t ≠ s → perturbedPath a b q θ s = perturbedPath a b q θ t →
        (∀ u, u ≠ s → u ≠ t → perturbedPath a b q θ u ≠ perturbedPath a b q θ s) ∧
        ∀ k, ∀ u ∈ J k, g k u ≠ perturbedPath a b q θ s := by
  have : Countable P := hP.to_subtype
  have hnull : μ ({θ | ∃ s ∈ Ioo a b, deriv (perturbedPath a b q θ) s = 0} ∪
      (⋃ x : P, {θ | ∃ s ∈ Ioo a b, perturbedPath a b q θ s = x}) ∪
      (⋃ k, {θ | ∃ s ∈ Ioo a b, ∃ u ∈ J k, perturbedPath a b q θ s = g k u ∧
        ¬LinearIndependent ℝ ![deriv (perturbedPath a b q θ) s, deriv (g k) u]}) ∪
      {θ | ∃ s ∈ Ioo a b, ∃ t, t ≠ s ∧ perturbedPath a b q θ s = perturbedPath a b q θ t ∧
        ¬LinearIndependent ℝ ![deriv (perturbedPath a b q θ) s,
          deriv (perturbedPath a b q θ) t]} ∪
      {θ | ∃ s ∈ Ioo a b, ∃ t ∈ Ioo a b, ∃ u, t ≠ s ∧ u ≠ s ∧ u ≠ t ∧
        perturbedPath a b q θ s = perturbedPath a b q θ u ∧
        perturbedPath a b q θ t = perturbedPath a b q θ u} ∪
      ⋃ k, {θ | ∃ s ∈ Ioo a b, ∃ t ∈ Ioo a b, ∃ u ∈ J k, t ≠ s ∧
        perturbedPath a b q θ s = g k u ∧ perturbedPath a b q θ t = g k u}) = 0 :=
    measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (null_setOf_deriv_eq_zero μ hq)
        (measure_iUnion_null fun x => null_setOf_eq_point μ hq _))
      (measure_iUnion_null fun k => null_setOf_tangent_curve μ hq (hJ k) (hg k)))
      (null_setOf_tangent_self μ hq)) (null_setOf_triple μ hq))
      (measure_iUnion_null fun k => null_setOf_crossing_on_curve μ hq (hJ k) (hg k))
  filter_upwards [compl_mem_ae_iff.2 hnull] with θ hθ s hs
  simp only [mem_compl_iff, mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_and,
    not_not] at hθ
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hθ
  exact ⟨h1 s hs, fun hP' => h2 ⟨_, hP'⟩ s hs rfl, fun k u hu he => h3 k s hs u hu he,
    fun t ht he => h4 s hs t ht he, fun t ht hts he =>
      ⟨fun u hus hut hu => h5 s hs t ht u hts hus hut hu.symm (he.symm.trans hu.symm),
        fun k u hu hk => h6 k s hs t ht u hu hts hk.symm (he.symm.trans hk.symm)⟩⟩

end Canon.MarkedSurface

end
