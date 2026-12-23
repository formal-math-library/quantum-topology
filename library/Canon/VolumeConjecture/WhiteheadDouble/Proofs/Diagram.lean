import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Bridge.Proofs.KnotPolynomial.WhiteheadGrowth
import Canon.Knot.WhiteheadDouble
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.FramedReidemeister
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.SatelliteFramedTube

/-!
# Diagrams of twisted Whitehead doubles

The companion of a Whitehead double with `t` full twists has a plane diagram of writhe `t`.  Along
its blackboard framing the twists of the pattern disappear, so the double is the clasp laid in the
plane along the diagram, and its diagram is the doubled diagram.

## Main result

* `VolumeConjecture.TwistedDouble.exists_doubled_diagram`
-/

noncomputable section

open Set Filter Function Real Topology Canon
open scoped Manifold ContDiff

namespace VolumeConjecture.TwistedDouble

/-- The curves `(a sin x, ρ + r cos x + i κ sin 2x)`, `x = 2πt`, in the coordinates of a solid torus
of period one. -/
def swing (a ρ r κ t : ℝ) : ℝ × ℂ :=
  (a * sin (2 * π * t), ⟨ρ + r * cos (2 * π * t), κ * sin (2 * (2 * π * t))⟩)

/-- Such a curve that swings round more than half the solid torus and less than the whole of it, to
either side, is embedded. -/
theorem isLoopPattern_swing {a ρ r κ : ℝ} (ha : 1 < 2 * a) (ha' : 2 * a < 2) (hr : r ≠ 0)
    (hκ : κ ≠ 0) : IsLoopPattern (swing a ρ r κ) := by
  refine ⟨?_, fun t => ?_, fun t t' k e => ?_, fun t e => ?_⟩
  · exact (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => a * sin (2 * π * t)).prodMk
      (Knot.Clasp.contDiff_mk (by fun_prop) (by fun_prop))
  · simp only [swing, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi,
      show 2 * (2 * π * t) + 2 * (2 * π) = 2 * (2 * π * t) + 2 * π + 2 * π by ring]
  · simp only [swing, Prod.ext_iff, Complex.ext_iff, Prod.fst_add, Prod.snd_add, add_zero,
      add_right_inj] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hc := mul_left_cancel₀ hr e₂
    have hs := mul_left_cancel₀ hκ e₃
    rw [sin_two_mul, sin_two_mul, hc] at hs
    have h1 := sin_sq_add_cos_sq (2 * π * t)
    have h1' := sin_sq_add_cos_sq (2 * π * t')
    have hsin : sin (2 * π * t') = sin (2 * π * t) := by
      by_cases h0 : cos (2 * π * t) = 0
      · rw [hc, h0] at h1'
        rw [h0] at h1
        refine (sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)).resolve_right fun h => ?_
        rw [h] at e₁
        have hk : (k : ℝ) ^ 2 = (2 * a) ^ 2 := by
          rw [show (k : ℝ) = -(2 * a) * sin (2 * π * t) by linarith, mul_pow, neg_sq]
          linear_combination (2 * a) ^ 2 * h1
        have h2 : (1 : ℝ) < (k : ℝ) ^ 2 := by rw [hk]; nlinarith
        have h3 : (k : ℝ) ^ 2 < 4 := by rw [hk]; nlinarith
        norm_cast at h2 h3
        have : k < 2 := by nlinarith
        have : -2 < k := by nlinarith
        interval_cases k <;> simp_all
      · exact mul_left_cancel₀ two_ne_zero (mul_right_cancel₀ h0 hs)
    obtain ⟨m, hm⟩ := (cos_eq_one_iff (2 * π * t' - 2 * π * t)).1 (by
      rw [cos_sub, hsin, hc]; linarith)
    exact ⟨m, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩
  · have hX : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hc := hX.sin.const_mul a
    have hs := (hX.cos.const_mul r).const_add ρ
    have hd : DifferentiableAt ℝ (swing a ρ r κ) t := hc.differentiableAt.prodMk
      ((Knot.Clasp.contDiff_mk (by fun_prop) (by fun_prop)).differentiable (by simp) t)
    have h := hd.hasDerivAt
    rw [e] at h
    have h₁ := hc.unique ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt t h)
    have h₂ := hs.unique ((Complex.reCLM.comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt t h)
    simp only [map_zero, mul_eq_zero, hr, false_or, two_ne_zero, pi_ne_zero, or_false, neg_eq_zero,
      show a ≠ 0 by intro h0; linarith] at h₁ h₂
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [h₁, h₂] at this
    norm_num at this

/-- In coordinates about a knot, the thin copies of a pattern are knots. -/
theorem eventually_exists_isLoopLink {G : ℝ → ℂ → EuclideanSpace ℝ (Fin 3)} (hG : IsFrameMap G)
    {P : ℝ → ℝ × ℂ} (hP : IsLoopPattern P) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ L, IsLoopLink G (thinLoop ε P) L :=
  (eventually_loopLink (G := fun _ => G) (P := fun _ => P) (hG.contDiff.comp contDiff_snd)
    (hP.contDiff.comp contDiff_snd) (fun _ _ => hG) fun _ _ => hP).mono fun _ h =>
      h.1 0 (left_mem_Icc.2 zero_le_one)

/-- In coordinates about a knot, thin copies of the Whitehead clasp are isotopic to thin copies of
the flattened double strand with a clasp. -/
theorem isLoopModel_flat {G : ℝ → ℂ → EuclideanSpace ℝ (Fin 3)} (hG : IsFrameMap G) {e ρ r : ℝ}
    (he : e ≠ 0) (hr : 0 < r) {M : Canon.Link}
    (h : IsLoopModel G (swing (3 / 4) ρ r (e / 4)) M) :
    IsLoopModel G (DoublePattern.curve (-e) 1) M := by
  have hG2 : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.2.1 y.2.2 := hG.contDiff.comp contDiff_snd
  have hcurve : IsLoopModel G (DoublePattern.curve (-e) 0) M := by
    let P : ℝ → ℝ → ℝ × ℂ := fun u t =>
      ((swing (2 / 3 + u / 12) (u * ρ) ((1 - u) / 2 + u * r) ((1 + u) * (e / 8)) t).1,
        Complex.exp (((π * (1 - u) : ℝ) : ℂ) * Complex.I) *
          (swing (2 / 3 + u / 12) (u * ρ) ((1 - u) / 2 + u * r) ((1 + u) * (e / 8)) t).2)
    have hP : ContDiff ℝ ∞ (uncurry P) := by
      refine ContDiff.prodMk (by simp only [swing]; fun_prop) (ContDiff.mul ?_
        (Knot.Clasp.contDiff_mk (by fun_prop) (by fun_prop)))
      exact ((Complex.ofRealCLM.contDiff.comp (by fun_prop :
        ContDiff ℝ ∞ fun p : ℝ × ℝ => π * (1 - p.1))).mul contDiff_const).cexp
    have hPu : ∀ u ∈ Icc (0 : ℝ) 1, IsLoopPattern (P u) := fun u hu => by
      have hr' : 0 < (1 - u) / 2 + u * r := by
        rcases hu.1.eq_or_lt with rfl | h
        · norm_num
        · linarith [mul_pos h hr, hu.2]
      exact (isLoopPattern_swing (by linarith [hu.1]) (by linarith [hu.2]) hr'.ne'
        (mul_ne_zero (by linarith [hu.1]) (by simpa using he))).mul_const (Complex.exp_ne_zero _)
    have h1 : P 1 = swing (3 / 4) ρ r (e / 4) := by
      funext t
      simp only [P, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
        zero_div, zero_add]
      norm_num
      congr 1
      ring
    have h0 : P 0 = DoublePattern.curve (-e) 0 := by
      funext t
      refine Prod.ext (by simp [P, swing, DoublePattern.curve]) (Complex.ext ?_ ?_) <;>
        simp [P, swing, DoublePattern.curve, DoublePattern.spread, DoublePattern.lift,
          Complex.exp_pi_mul_I, sin_two_mul (2 * π * t)] <;> ring
    rw [← h0]
    exact IsLoopModel.of_family (G := fun _ => G) hG2 hP (fun _ _ => hG) hPu (h1 ▸ h)
  have hflat := IsLoopModel.of_family (G := fun _ => G) (M := M)
    (P := fun u => DoublePattern.curve (-e) (1 - u)) hG2
    ((DoublePattern.contDiff_curve (-e)).comp
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)) (fun _ _ => hG)
    (fun u hu => DoublePattern.isLoopPattern_curve (neg_ne_zero.2 he)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  simpa using hflat (by simpa using hcurve)

/-- A twisted Whitehead double is a satellite of the companion with the twisted clasp. -/
theorem isSatelliteLink_of_isWhiteheadDouble
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {C K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℤ} {b : Bool}
    (h : Knot.IsWhiteheadDouble o C t b K) :
    Knot.IsSatelliteLink o C 0 (fun _ => 0)
      (fun _ : Fin 1 => Knot.Tube.twistMap t ∘ Knot.whiteheadClasp b) K := by
  obtain ⟨T, h0, ho, D, hD, hKD⟩ := h
  refine Knot.isSatelliteLink_knot_iff.2 ⟨fun _ => (Knot.Tube.contDiff_twistMap t).comp ?_,
    fun _ s => ?_, T, h0, ho, D, fun i s => ?_, hKD⟩
  · exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => 3 * π / 2 * sin s).prodMk
      (Knot.Clasp.contDiff_mk (by fun_prop) (by fun_prop))
  · have h : ‖(Knot.whiteheadClasp b s).2‖ ^ 2 < 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hsgn : ((if b then 1 else -1 : ℝ)) ^ 2 = 1 := by cases b <;> norm_num
      simp only [Knot.whiteheadClasp]
      nlinarith [sin_sq_le_one (2 * s), neg_one_le_cos s, cos_le_one s]
    rw [comp_apply, Knot.Tube.twistMap, norm_mul]
    rw [show ((t : ℂ) * ((Knot.whiteheadClasp b s).1 : ℂ) * Complex.I) =
      ((t * (Knot.whiteheadClasp b s).1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hD s

/-- **Diagrams of twisted doubles.** For a Whitehead double with any number of full twists, some
diagram of the companion, doubled, is a diagram of the double; it has the writhe of its clasp. -/
theorem exists_doubled_diagram {t : ℤ} {b : Bool}
    {C K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsWhiteheadDouble (Manifold.sphereOrientation 3) C t b K)
    {c k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hc : C.IsotopicB c.toSphere)
    (hk : K.IsotopicB k.toSphere) :
    ∃ (D D' : LinkDiagram) (X : CutDiagram) (ψ : Fin X.numCrossings ≃ Fin D.numCrossings)
      (σ : Bool), D.Represents c.toPeriodOne ∧ D'.Represents k.toPeriodOne ∧
        (∀ x, D.edge (Prod.map ψ id x) = Prod.map ψ id (X.closeEdge x)) ∧
        D'.toUnorientedDiagram.IsIso (X.whiteheadDouble σ) ∧
        D'.writhe = if σ then -2 else 2 := by
  -- a companion in general position whose plane diagram has writhe `t`
  obtain ⟨D₀, hD₀⟩ := c.exists_isDiagramOf
  obtain ⟨D₁, hw, hiff⟩ := D₀.exists_writhe_eq_add (t - D₀.writhe)
  obtain ⟨M, hcM, hM⟩ := (hiff c).1 hD₀
  obtain ⟨δ₀, hδ₀, hthin⟩ := Knot.IsSatelliteLink.exists_blackboard_tube hM
  obtain ⟨D, hD⟩ := hM.isGeneric_toPeriodOne.exists_isProjectionOf
  have hMk : M.toPeriodOne.IsKnot := rfl
  set γ := M.toPeriodOne.curve (0 : Fin 1) with hγ
  have hB : IsFrameMap (blackboardFrame γ) :=
    isFrameMap_blackboardFrame (M.toPeriodOne.isShadowImmersed hD.1.immersed (0 : Fin 1))
      fun x x' h => (M.toPeriodOne.eq_imp _ _ _ _ h).2
  -- along the blackboard framing the double is the clasp
  have hclasp : IsLoopModel (blackboardFrame γ)
      (swing (3 / 4) (1 / (4 * π)) (1 / (8 * π)) ((if b then 1 else -1) / 4)) k.toPeriodOne := by
    filter_upwards [Ioc_mem_nhdsGT hδ₀] with δ hδ L hL
    obtain ⟨e, he⟩ := hL
    obtain ⟨S, hS, hKS⟩ := hthin δ hδ.1 hδ.2 (isSatelliteLink_of_isWhiteheadDouble hK)
      (hc.trans (Knot.Link.isotopic_toSphere_iff.2 hcM))
    refine (Link.isIsotopic_of_curve_eq (L' := S.toPeriodOne) e (Equiv.refl _) fun i => ?_).trans
      (Knot.Link.isIsotopic_toPeriodOne (Knot.Link.isotopic_of_isotopic_toSphere_both hKS hk))
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    subst hi
    rw [he]
    funext x
    have htw : Knot.Tube.twistMap (-D₁.writhe) (Knot.Tube.twistMap t
        (Knot.whiteheadClasp b (2 * π * x))) = Knot.whiteheadClasp b (2 * π * x) := by
      rw [hw, add_sub_cancel, Knot.Tube.twistMap_neg_twistMap]
    change _ = S 0 (2 * π * x)
    rw [hS]
    have hθ : (Knot.Tube.twistMap t (Knot.whiteheadClasp b (2 * π * x))).1 =
        2 * π * (3 / 4 * sin (2 * π * x)) := by
      simp only [Knot.Tube.twistMap, Knot.whiteheadClasp]
      ring
    have hd : deriv γ (3 / 4 * sin (2 * π * x)) =
        (2 * π) • deriv (M 0) (2 * π * (3 / 4 * sin (2 * π * x))) :=
      Knot.Link.deriv_curve_comp_const_mul (M 0) _ _
    have hγx : γ (3 / 4 * sin (2 * π * x)) = M 0 (2 * π * (3 / 4 * sin (2 * π * x))) := rfl
    simp only [comp_apply, htw, hθ]
    simp only [blackboardFrame, linFrame, thinLoop, swing, blackboardField, hd, hγx,
      Diagram.leftNormal, Knot.whiteheadClasp]
    ext i
    fin_cases i <;> cases b <;> simp <;> first | exact .inl (by ring) | (field_simp; ring)
  -- the clasp is the flattened double strand, its band spread along the diagram
  obtain ⟨X, ψ, Φ, hclose, hev⟩ :=
    DoublePattern.exists_isProjectionOf_double hMk hD (0 : Fin 1) (!b)
  have hb : -(if b then 1 else -1 : ℝ) = if !b then 1 else -1 := by cases b <;> simp
  have hP := DoublePattern.isLoopPattern_curve (s := if !b then 1 else -1)
    (by cases b <;> simp) (right_mem_Icc.2 zero_le_one)
  have hflat := (isLoopModel_reparam_iff hB hP Φ).2 (hb ▸ isLoopModel_flat hB
    (by cases b <;> simp) (by positivity) hclasp)
  obtain ⟨ε, ⟨h₁, h₂⟩, L, hL⟩ :=
    ((hev.and hflat).and (eventually_exists_isLoopLink hB (hP.reparam Φ))).exists
  obtain ⟨D', hD', hiso, hw'⟩ := h₁ L hL
  exact ⟨D, D', X, ψ, !b, ⟨M.toPeriodOne, Knot.Link.isIsotopic_toPeriodOne hcM, hD⟩,
    ⟨L, (h₂ L hL).symm, hD'⟩, hclose, hiso, hw'⟩

end VolumeConjecture.TwistedDouble
