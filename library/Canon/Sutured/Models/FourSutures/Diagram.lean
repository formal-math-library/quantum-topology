/-
A diagram of the solid torus with four longitudinal sutures.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Admissible
import Canon.Sutured.Models.FourSutures.Gradient
import Canon.Sutured.Models.SolidTorusSpinc

/-!
# A diagram of the solid torus with four longitudinal sutures

A trajectory from the zero of index one lies over the line `w₀ = w₁` of the disc and one to the zero
of index two over the line `w₀ = -w₁`.  So the two meet the level zero in circles that cross
transversally, at the points `±i` of the core, and the field is that of a diagram with one circle of
each kind and two crossings.

## Main results

* `Sutured.FourSutures.exists_diagram`: the diagram and its two crossings.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter Manifold Manifold3

noncomputable section

namespace Sutured.FourSutures

open SolidTorusExample (immersion ambientMap derivEquiv turned re_sq_add_im_sq)

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### Trajectories in the coordinates -/

/-- The velocity of the coordinates on the field. -/
theorem mvfderiv_pair_field (p : SolidTorus) :
    mvfderiv (𝓡∂ 3) pair p (field p) = velocity (pair p) :=
  mvfderiv_comp_pair (F := id) p differentiableAt_id
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (velocity (pair p))).const_add (pair p))

/-- A vector along which the coordinates do not move is zero. -/
theorem eq_zero_of_mvfderiv_pair {p : SolidTorus} {v : TangentSpace (𝓡∂ 3) p}
    (h : mvfderiv (𝓡∂ 3) pair p v = 0) : v = 0 := by
  have hA : DifferentiableAt ℝ ambientMap (pair p) := by
    have hc : ∀ i, DifferentiableAt ℝ (fun q : ℂ × E2 => q.2 i) (pair p) := fun i =>
      (((contDiff_piLp_apply 2).comp contDiff_snd).differentiable (n := ∞) (by simp) _)
    refine differentiableAt_piLp 2 |>.2 fun i => ?_
    fin_cases i
    · exact ((hc 0).const_add 2).mul (Complex.reCLM.differentiableAt.comp _ differentiableAt_fst)
    · exact ((hc 0).const_add 2).mul (Complex.imCLM.differentiableAt.comp _ differentiableAt_fst)
    · exact hc 1
  refine (derivEquiv p).map_eq_zero_iff.1 ?_
  have h1 := congrArg (fun L => L v) (mfderiv_comp p hA.mdifferentiableAt
    ((contMDiff_pair p).mdifferentiableAt (by simp)))
  refine Eq.trans h1 ?_
  show mfderiv 𝓘(ℝ, ℂ × E2) 𝓘(ℝ, E3) ambientMap (pair p) (mvfderiv (𝓡∂ 3) pair p v) = 0
  rw [h]
  exact map_zero _

/-- The velocity of the coordinates of a curve. -/
theorem hasDerivWithinAt_pair {c : ℝ → SolidTorus} {s : Set ℝ} {t : ℝ} {L : ℝ →L[ℝ] E3}
    (h : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c s t L) :
    HasDerivWithinAt (fun r => pair (c r)) (mvfderiv (𝓡∂ 3) pair (c t) (L 1)) s t := by
  have hp := ((contMDiff_pair (c t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := hp.comp_hasMFDerivWithinAt t h
  have h2 : HasFDerivWithinAt (fun r => pair (c r))
      ((show E3 →L[ℝ] ℂ × E2 from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × E2) pair (c t)).comp L) s t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
  exact h2.hasDerivWithinAt

/-- A curve that moves with the field (`τ = 1`) or against it (`τ = -1`) and came from the core lies
over the line `w₀ = τ w₁`. -/
theorem eq_of_tendsto_core {τ : ℝ} (hτ : τ ^ 2 = 1) {c : ℝ → SolidTorus} {a : SolidTorus}
    (hc : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt (fun r => pair (c r)) (τ • velocity (pair (c t)))
      (Iic 0) t) (ha : Tendsto c atBot (𝓝 a)) (ha0 : (pair a).2 = 0) :
    (pair (c 0)).2 0 = τ * (pair (c 0)).2 1 := by
  set g : ℝ → ℝ := fun t => (pair (c t)).2 0 - τ * (pair (c t)).2 1 with hg
  have hgd : ∀ t ∈ Iic (0 : ℝ),
      HasDerivWithinAt g (-(1 + τ * bend (pair (c t)).2) * g t) (Iic 0) t := by
    intro t ht
    have h := fun i => ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℂ E2)).hasFDerivAt.comp_hasDerivWithinAt t (hc t ht)
    refine ((h 0).sub ((h 1).const_mul τ)).congr_deriv ?_
    simp [velocity, hg]
    linear_combination (-(pair (c t)).2 0) * hτ
  have hanti : AntitoneOn (fun t => g t ^ 2) (Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (fun t ht => ((hgd t ht).pow 2).continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Iic] at ht ⊢
      have h := (hgd t (le_of_lt (show t < 0 from ht))).mono Iio_subset_Iic_self
      exact (h.pow 2).differentiableWithinAt
    · rw [interior_Iic] at ht
      have h := ((hgd t (le_of_lt (show t < 0 from ht))).hasDerivAt (Iic_mem_nhds ht)).pow 2
      rw [show deriv (fun t => g t ^ 2) t = _ from h.deriv]
      have hb := bend_sq_lt_one (SolidTorus.disc (c t)).norm_val_le
      have hb' : (τ * bend (pair (c t)).2) ^ 2 < 1 := by rw [mul_pow, hτ, one_mul]; exact hb
      have := (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hb')).1
      simp
      nlinarith [sq_nonneg (g t)]
  have hlim : Tendsto (fun t => g t ^ 2) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t => pair (c t)) atBot (𝓝 (pair a)) :=
      (contMDiff_pair.continuous.tendsto a).comp ha
    have h2 : Continuous fun q : ℂ × E2 => (q.2 0 - τ * q.2 1) ^ 2 := by
      have hc : ∀ i, Continuous fun q : ℂ × E2 => q.2 i := fun i =>
        (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous.comp continuous_snd
      exact ((hc 0).sub (continuous_const.mul (hc 1))).pow 2
    have h3 : Tendsto (fun t => g t ^ 2) atBot (𝓝 (((pair a).2 0 - τ * (pair a).2 1) ^ 2)) :=
      (h2.tendsto (pair a)).comp h1
    simpa [ha0] using h3
  have h0 : g 0 ^ 2 ≤ 0 := ge_of_tendsto hlim ((eventually_le_atBot 0).mono fun t ht =>
    hanti ht self_mem_Iic ht)
  have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h0 (sq_nonneg _))
  exact sub_eq_zero.1 this

/-- The trajectories from the zero of index one meet the level zero over `w₀ = w₁`. -/
theorem eq_of_mem_ascendingTrace {q : SolidTorus} (hq : q ∈ ascendingTrace field height lowZero) :
    (pair q).2 0 = (pair q).2 1 := by
  obtain ⟨-, -, c, hc, rfl, hct⟩ := hq
  refine (eq_of_tendsto_core (τ := 1) (by norm_num) (fun t ht => ?_) hct
    (congrArg Prod.snd pair_lowZero)).trans (one_mul _)
  refine (hasDerivWithinAt_pair (hc t ht)).congr_deriv ?_
  rw [one_smul, ← mvfderiv_pair_field]
  exact congrArg _ (one_smul ℝ (show E3 from field (c t)))

/-- The trajectories to the zero of index two meet the level zero over `w₀ = -w₁`. -/
theorem eq_neg_of_mem_ascendingTrace {q : SolidTorus}
    (hq : q ∈ ascendingTrace (fun p => -field p) (fun p => -height p) highZero) :
    (pair q).2 0 = -(pair q).2 1 := by
  obtain ⟨-, -, c, hc, rfl, hct⟩ := hq
  refine (eq_of_tendsto_core (τ := -1) (by norm_num) (fun t ht => ?_) hct
    (congrArg Prod.snd pair_highZero)).trans (neg_one_mul _)
  refine (hasDerivWithinAt_pair (hc t ht)).congr_deriv ?_
  rw [neg_one_smul, ← mvfderiv_pair_field]
  refine (congrArg (mvfderiv (𝓡∂ 3) pair (c t)) (one_smul ℝ (show E3 from -field (c t)))).trans ?_
  exact map_neg _ _

/-- The traces of the two zeros on the level zero cross transversally. -/
theorem hasTransverseTraces :
    HasTransverseTraces (d := 1) field height (fun _ => lowZero) fun _ => highZero := by
  intro i j c c' hc hc' hcd hcd' h0 hv
  set u : E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ) with hu
  set D : ℂ × E2 := mvfderiv (𝓡∂ 3) pair (c' 0) u with hD
  have h2 : HasDerivAt (fun r => pair (c' r)) D 0 :=
    (hasDerivWithinAt_pair hcd'.hasMFDerivAt.hasMFDerivWithinAt (s := univ)).hasDerivAt univ_mem
  have h1 : HasDerivAt (fun r => pair (c r)) D 0 := by
    refine ((hasDerivWithinAt_pair hcd.hasMFDerivAt.hasMFDerivWithinAt (s := univ)).hasDerivAt
      univ_mem).congr_deriv ?_
    exact congrArg₂ (fun (p : SolidTorus) (v : E3) => mvfderiv (𝓡∂ 3) pair p v) h0 hv
  have hcoord : ∀ {b : ℝ → SolidTorus} (i : Fin 2), HasDerivAt (fun r => pair (b r)) D 0 →
      HasDerivAt (fun r => (pair (b r)).2 i) (D.2 i) 0 := fun i h =>
    ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ ℂ E2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  -- the disc does not move
  have hA : ∀ r, (pair (c r)).2 0 = (pair (c r)).2 1 := fun r =>
    eq_of_mem_ascendingTrace (hc ⟨r, rfl⟩)
  have hB : ∀ r, (pair (c' r)).2 0 = -(pair (c' r)).2 1 := fun r =>
    eq_neg_of_mem_ascendingTrace (hc' ⟨r, rfl⟩)
  have e1 : D.2 0 = D.2 1 := (hcoord 0 h1).unique ((hcoord 1 h1).congr_of_eventuallyEq
    (Eventually.of_forall hA))
  have e2 : D.2 0 = -D.2 1 := (hcoord 0 h2).unique ((hcoord 1 h2).neg.congr_of_eventuallyEq
    (Eventually.of_forall hB))
  have hD2 : D.2 = 0 := by
    ext i
    fin_cases i
    · show D.2 0 = 0
      linarith
    · show D.2 1 = 0
      linarith
  have hw : (pair (c 0)).2 = 0 := by
    have a1 := hA 0
    have a2 := hB 0
    rw [← h0] at a2
    ext i
    fin_cases i
    · show (pair (c 0)).2 0 = 0
      linarith
    · show (pair (c 0)).2 1 = 0
      linarith
  -- nor does the circle
  have hl : ∀ r, lifted (pair (c r)) = 0 := fun r => (height_eq_zero_iff _).1 (hc ⟨r, rfl⟩).2.1
  have hpos : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  set z := (pair (c 0)).1 with hz
  have hp0 : pair (c 0) = (z, 0) := Prod.ext rfl hw
  have hzre : z.re = 0 := by
    have := hl 0
    rw [hp0, lifted_core] at this
    have h : expNegInvGlue (1 / 2) * z.re = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_left hpos.ne'
  have hd : HasDerivAt (fun s : ℝ => lifted (pair (c 0) + s • D))
      (expNegInvGlue (1 / 2) * D.1.re / 4) 0 := by
    have h : (fun s : ℝ => lifted (pair (c 0) + s • D)) = fun s =>
        expNegInvGlue (1 / 2) * (z.re + s * D.1.re) / 4 := funext fun s => by
      rw [hp0, show ((z, 0) : ℂ × E2) + s • D = (z + s • D.1, 0) from
        Prod.ext rfl (by simp [hD2]), lifted_core]
      simp
    rw [h]
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const D.1.re).const_add z.re).const_mul
      (expNegInvGlue (1 / 2))).div_const 4
  have hDre : D.1.re = 0 := by
    have hF := (contDiff_lifted.differentiable (by simp) (pair (c 0))).hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => pair (c 0) + s • D) D 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add (pair (c 0))
    have a1 := (hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique hd
    have a2' : HasDerivAt (fun r => lifted (pair (c r))) (fderiv ℝ lifted (pair (c 0)) D) 0 :=
      hF.comp_hasDerivAt_of_eq (0 : ℝ) h1 rfl
    have a2 := a2'.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hl))
    have h : expNegInvGlue (1 / 2) * D.1.re = 0 := by linarith [a1.symm.trans a2]
    exact (mul_eq_zero.1 h).resolve_left hpos.ne'
  have hDim : D.1.im = 0 := by
    have hre : HasDerivAt (fun r => (pair (c r)).1.re) D.1.re 0 :=
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ E2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have him : HasDerivAt (fun r => (pair (c r)).1.im) D.1.im 0 :=
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ E2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h := ((hre.pow 2).add (him.pow 2)).unique
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun r => re_sq_add_im_sq (SolidTorus.angle (c r))))
    have hz1 : z.re ^ 2 + z.im ^ 2 = 1 := re_sq_add_im_sq (SolidTorus.angle (c 0))
    rw [hzre] at hz1
    have hzim : z.im ≠ 0 := fun h => by rw [h] at hz1; norm_num at hz1
    have h' : z.im * D.1.im = 0 := by
      simp only [← hz, hDre] at h
      norm_num at h
      exact mul_eq_zero.2 h
    exact (mul_eq_zero.1 h').resolve_left hzim
  exact eq_zero_of_mvfderiv_pair (p := c' 0) (v := u) (Prod.ext (Complex.ext hDre hDim) hD2)

/-! ### The diagram -/

/-- The field is that of a balanced diagram. -/
theorem exists_balancedDiagram :
    ∃ D : BalancedDiagram sutures, D.size = 1 ∧ D.field = field ∧ D.height = height := by
  have hz : ∀ i, field ((fun _ : Fin 1 => lowZero) i) = 0 := fun _ =>
    (field_eq_zero_iff' _).2 (Or.inl rfl)
  have hz' : ∀ i, field ((fun _ : Fin 1 => highZero) i) = 0 := fun _ =>
    (field_eq_zero_iff' _).2 (Or.inr rfl)
  refine isGradientLike_field.exists_balancedDiagram rfl (fun x hx => ?_)
    ⟨(abs_lt.1 (isGradientLike_field.abs_lt_one_of_zero (hz 0))).1, isLowerSaddle_lowZero.2⟩
    ⟨isUpperSaddle_highZero.2, (abs_lt.1 (isGradientLike_field.abs_lt_one_of_zero (hz' 0))).2⟩
    (fun _ => rfl) (fun _ => rfl) hasTransverseTraces
  refine ⟨band 0 (1, 0), ?_, mem_iUnion.2 ⟨(0 : Fin 4), (1, 0), by norm_num, rfl⟩⟩
  exact SolidTorusExample.isPreconnected_boundary.subset_connectedComponentIn hx subset_rfl
    (sutures.collar_subset (0 : Fin 4) ⟨(1, 0), rfl⟩)

end Sutured.FourSutures
