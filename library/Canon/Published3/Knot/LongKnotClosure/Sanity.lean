/-
Tests for the closure of a long knot and for isotopy inside a ball.
-/
import Canon.Published3.Knot.LongKnotClosure
import Canon.Knot.Standard
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for `Published3.LongKnot.closure` and `Published3.LongKnot.IsotopicWithin`

The closure consists of the long knot and the point at infinity.  The straight line closes up to a
trivial knot, and isotopic long knots have isotopic closures.  Two long knots are isotopic exactly
when they are isotopic inside some ball.
-/

namespace Published3.LongKnot.ClosureSanity

open scoped Manifold ContDiff
open Knot

/-- Value. The angle `π` belongs to the pole of the 3-sphere, the point at infinity. -/
theorem closure_pi (J : Knot.LongKnot) :
    (closure J 0 Real.pi : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, 1] :=
  if_pos Real.cos_pi_div_two

/-- Value. The closed knot runs along the long knot in its direction: the parameter `t` of the long
knot belongs to the angle `2 arctan t`. -/
theorem closure_two_mul_arctan (J : Knot.LongKnot) (t : ℝ) :
    closure J 0 (2 * Real.arctan t) = stereoInv (J t) := by
  refine Subtype.ext ?_
  change closedCurve J (2 * Real.arctan t) = _
  have e : 2 * Real.arctan t / 2 = Real.arctan t := by ring
  rw [closedCurve, e, if_neg (Real.cos_arctan_pos t).ne', Real.tan_arctan]

/-- Property. The closure consists of the point at infinity and of the points of the long knot. -/
theorem mem_carrier_closure_iff (J : Knot.LongKnot)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (closure J).carrier ↔ x.1 = !₂[0, 0, 0, 1] ∨ ∃ t, x = stereoInv (J t) := by
  constructor
  · intro h
    obtain ⟨i, θ, rfl⟩ := Set.mem_iUnion.1 h
    by_cases hc : Real.cos (θ / 2) = 0
    · exact Or.inl (if_pos hc)
    · exact Or.inr ⟨Real.tan (θ / 2), Subtype.ext (if_neg hc)⟩
  · rintro (h | ⟨t, rfl⟩)
    · exact Set.mem_iUnion.2 ⟨0, Real.pi, Subtype.ext ((closure_pi J).trans h.symm)⟩
    · exact Set.mem_iUnion.2 ⟨0, _, closure_two_mul_arctan J t⟩

/-- Property. Isotopic long knots have isotopic closures. -/
theorem closure_isotopicB {J J' : Knot.LongKnot} (h : J.Isotopic J') :
    (closure J).IsotopicB (closure J') := by
  obtain ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩ := h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ⟨fun u => closure (F u), fun _ => Manifold.contMDiff_sphere_prod_of_contDiff
    (contDiff_closedCurve_family hF hR) fun p => closedCurve_mem_sphere _ _, rfl, rfl⟩

/-- The great circle through `e₀` and a second unit vector of the plane of `e₁` and `e₃`, which
turns with `u`. -/
noncomputable def turned (u θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.sin (θ + Real.pi / 2 * u),
    -Real.cos (θ + Real.pi / 2 * u) * Real.sin (Real.pi / 2 * u), 0,
    -Real.cos (θ + Real.pi / 2 * u) * Real.cos (Real.pi / 2 * u)]

/-- The turning great circles depend smoothly on both parameters. -/
theorem contDiff_turned : ContDiff ℝ ∞ fun p : ℝ × ℝ => turned p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + Real.pi / 2 * p.1 := by fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.pi / 2 * p.1 := by fun_prop
  fin_cases i
  · exact h1.sin
  · exact h1.cos.neg.mul h2.sin
  · exact contDiff_const
  · exact h1.cos.neg.mul h2.cos

/-- Each of the turning great circles is smooth. -/
theorem contDiff_turned_right (u : ℝ) : ContDiff ℝ ∞ (turned u) := by
  have h0 : ContDiff ℝ ∞ fun θ : ℝ => (u, θ) := contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def] using contDiff_turned.comp h0

/-- The turning great circles lie on the sphere. -/
theorem turned_mem (u θ : ℝ) : turned u θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  have h1 := Real.sin_sq_add_cos_sq (θ + Real.pi / 2 * u)
  have h2 := Real.sin_sq_add_cos_sq (Real.pi / 2 * u)
  simp only [turned, Real.norm_eq_abs, sq_abs, PiLp.toLp_apply]
  simp
  linear_combination h1 + Real.cos (θ + Real.pi / 2 * u) ^ 2 * h2

/-- The turning great circles have a velocity of length one. -/
theorem deriv_turned_ne_zero (u θ : ℝ) : deriv (turned u) θ ≠ 0 := by
  intro h
  have hd := ((contDiff_turned_right u).differentiable (by simp) θ).hasDerivAt
  rw [h] at hd
  have hp (i : Fin 4) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt θ hd
  simp only [map_zero] at hp
  have ha : HasDerivAt (fun θ => θ + Real.pi / 2 * u) 1 θ := (hasDerivAt_id θ).add_const _
  have h0 := (ha.sin).unique (hp 0)
  have h1 := ((ha.cos.neg).mul_const (Real.sin (Real.pi / 2 * u))).unique (hp 1)
  have h3 := ((ha.cos.neg).mul_const (Real.cos (Real.pi / 2 * u))).unique (hp 3)
  have e1 := Real.sin_sq_add_cos_sq (θ + Real.pi / 2 * u)
  have e2 := Real.sin_sq_add_cos_sq (Real.pi / 2 * u)
  nlinarith

/-- The turning great circles are simple closed curves. -/
theorem turned_injective (u : ℝ) {s t : ℝ} (h : turned u s = turned u t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h0 : Real.sin (s + Real.pi / 2 * u) = Real.sin (t + Real.pi / 2 * u) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 : -Real.cos (s + Real.pi / 2 * u) * Real.sin (Real.pi / 2 * u) =
      -Real.cos (t + Real.pi / 2 * u) * Real.sin (Real.pi / 2 * u) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h3 : -Real.cos (s + Real.pi / 2 * u) * Real.cos (Real.pi / 2 * u) =
      -Real.cos (t + Real.pi / 2 * u) * Real.cos (Real.pi / 2 * u) :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  have hc : Real.cos (s + Real.pi / 2 * u) = Real.cos (t + Real.pi / 2 * u) := by
    linear_combination -Real.sin (Real.pi / 2 * u) * h1 - Real.cos (Real.pi / 2 * u) * h3 -
      (Real.cos (s + Real.pi / 2 * u) - Real.cos (t + Real.pi / 2 * u)) *
        Real.sin_sq_add_cos_sq (Real.pi / 2 * u)
  obtain ⟨k, hk⟩ := unknotCurve_injective (s := s + Real.pi / 2 * u) (t := t + Real.pi / 2 * u)
    (by rw [unknotCurve, unknotCurve, h0, hc])
  exact ⟨k, by linarith⟩

/-- The turning great circle as a knot. -/
noncomputable def turnedKnot (u : ℝ) :
    Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Link.ofSphereCurve (fun _ => turned u) (fun _ => contDiff_turned_right u) (fun _ => turned_mem u)
    (fun _ θ => by
      simp only [turned, add_right_comm θ (2 * Real.pi), Real.sin_add_two_pi, Real.cos_add_two_pi])
    (fun _ => deriv_turned_ne_zero u)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, turned_injective u h⟩)

/-- Example. The closure of the straight line is a trivial knot. -/
theorem closure_straight_isotopicB : (closure straight).IsotopicB unknot.toSphere := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine ⟨turnedKnot, fun _ => Manifold.contMDiff_sphere_prod_of_contDiff contDiff_turned
    fun p => turned_mem p.1 p.2, Link.ext fun i θ => Subtype.ext ?_,
    Link.ext fun i θ => Subtype.ext ?_⟩
  · change turned 0 θ = closedCurve straight θ
    rw [closedCurve_eq_greatCircle straight (R := 0) (fun _ _ => rfl) (Or.inr (abs_nonneg _))]
    simp [turned]
  · change turned 1 θ = stereoInv (unknotCurve θ)
    have hn : ‖unknotCurve θ‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
      simp [unknotCurve]
    rw [stereoInv_of_norm_eq_one hn]
    simp [turned, unknotCurve, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]

/-- Property. Two long knots are isotopic exactly when they are isotopic inside some ball. -/
theorem isotopic_iff_exists_isotopicWithin (J J' : Knot.LongKnot) :
    J.Isotopic J' ↔ ∃ R, IsotopicWithin R J J' := by
  constructor
  · rintro ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩
    have hc : Continuous fun p : ℝ × ℝ => ‖F p.1 p.2‖ := hF.continuous.norm
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-R) R)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max (B + 1) R, fun u => F (Real.smoothTransition u), ?_, fun u t ht =>
      hR _ t ((le_max_right _ _).trans ht), fun u t ht => ?_, by simp, by simp⟩
    · exact hF.comp (f := fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2))
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    · by_cases h : R ≤ |t|
      · rw [hR _ t h]
        simpa [Knot.LongKnot.line, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
          using ht
      · have h1 := hB (Real.smoothTransition u, t) ⟨⟨Real.smoothTransition.nonneg u,
          Real.smoothTransition.le_one u⟩, abs_le.1 (not_le.1 h).le⟩
        rw [norm_norm] at h1
        exact (h1.trans_lt (lt_add_one B)).trans_le (le_max_left _ _)
  · rintro ⟨R, F, hF, hR, -, h0, h1⟩
    exact ⟨F, hF, ⟨R, hR⟩, h0, h1⟩

/-- Property. A long knot is isotopic to itself inside a ball exactly when it is the fixed straight
line outside the ball and has the rest of its points inside. -/
theorem isotopicWithin_self_iff (R : ℝ) (J : Knot.LongKnot) : IsotopicWithin R J J ↔
    (∀ t, R ≤ |t| → J t = Knot.LongKnot.line t) ∧ ∀ t, |t| < R → ‖J t‖ < R := by
  constructor
  · rintro ⟨F, -, h1, h2, rfl, -⟩
    exact ⟨h1 0, h2 0⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun _ => J, J.contDiff'.comp contDiff_snd, fun _ => h1, fun _ => h2, rfl, rfl⟩

end Published3.LongKnot.ClosureSanity
