/-
The link of the cusp and its HOMFLY-PT invariant.
-/
import Canon.Diagram.Witnesses.SkeinTriples
import Canon.Homfly.Polynomial
import Canon.Homfly.SeriesExpansion
import Canon.Homfly.Witnesses.HopfValue
import Canon.Knot.Torus
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.PositiveDiagrams
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.TrefoilTorusKnot
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.Oriented
import Canon.PlaneCurve.SingularityLink

/-!
# The link of `y² = x³`

At the radius `ε` the cusp `y² = x³` meets the sphere in the curve `t ↦ (r e^{2it}, s e^{3it})`,
where `r² + ε r³ = 1` and `s² = ε r³`; it runs positively and moves to the torus knot `T(3, 2)`
when the two radii are carried to `1/√2`.  So the link of the cusp is the right-handed trefoil.

## Main results

* `PlaneCurve.isSingularityLink_cusp_rightTrefoil`: the link of the cusp is the right-handed
  trefoil.
* `PlaneCurve.reducedSeries_of_isSingularityLink_cusp`: its reduced invariant is
  `a² q² + a² q⁻² - a⁴`.
-/

open MvPowerSeries hiding C
open Metric Knot
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace PlaneCurve

/-- The value of `y² - x³`. -/
theorem eval_cusp (a b : ℂ) : eval (X 1 ^ 2 - X 0 ^ 3) a b = b ^ 2 - a ^ 3 := by
  classical
  have hc : ∀ d, coeff d (X 1 ^ 2 - X 0 ^ 3 : convergentSeries).1 =
      (if d = Finsupp.single 1 2 then (1 : ℂ) else 0) -
        if d = Finsupp.single 0 3 then 1 else 0 := fun d => by
    show coeff d ((MvPowerSeries.X (R := ℂ) (1 : Fin 2)) ^ 2 - MvPowerSeries.X 0 ^ 3) = _
    rw [map_sub, X_pow_eq, X_pow_eq, coeff_monomial, coeff_monomial]
  have hne : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 3 := fun h => by
    simpa using DFunLike.congr_fun h 0
  rw [eval, tsum_eq_sum (s := {Finsupp.single 1 2, Finsupp.single 0 3}) fun d hd => ?_,
    Finset.sum_pair hne, hc, hc]
  · simp [hne, hne.symm, sub_eq_add_neg]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
    rw [hc, if_neg hd.1, if_neg hd.2]
    simp

/-- The complex coordinates of a polar point. -/
theorem complexCoords_polar (r s θ ψ : ℝ) :
    complexCoords (torusPoint r s θ ψ) =
      ![(r : ℂ) * Complex.exp (θ * Complex.I), (s : ℂ) * Complex.exp (ψ * Complex.I)] := by
  funext j
  fin_cases j <;> simp [complexCoords, Complex.ext_iff, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]

/-- The radii of the cusp in the sphere of radius `ε`. -/
theorem exists_cuspRadii {ε : ℝ} (hε : 0 < ε) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r ^ 2 + s ^ 2 = 1 ∧ s ^ 2 = ε * r ^ 3 := by
  obtain ⟨r, hr, hv⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (f := fun x => x ^ 2 + ε * x ^ 3) (by fun_prop)
    (show (1 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 2 + ε * 0 ^ 3) (1 ^ 2 + ε * 1 ^ 3) by
      constructor <;> norm_num; exact hε.le)
  have hr0 : 0 < r := hr.1.lt_of_ne fun h => by simp [← h] at hv
  have hs : Real.sqrt (ε * r ^ 3) ^ 2 = ε * r ^ 3 := Real.sq_sqrt (by positivity)
  exact ⟨r, Real.sqrt (ε * r ^ 3), hr0, by positivity, by rw [hs]; exact hv, hs⟩

/-- Every point of the cusp in the sphere lies on the curve `(r e^{2it}, s e^{3it})`. -/
theorem exists_torusPoint_of_mem_zeroLocus_cusp {ε r s : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (h1 : r ^ 2 + s ^ 2 = 1) (h2 : s ^ 2 = ε * r ^ 3) {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ∈ zeroLocus (X 1 ^ 2 - X 0 ^ 3) ε) :
    ∃ t : ℝ, (p : EuclideanSpace ℝ (Fin 4)) = torusPoint r s (2 * t) (3 * t) := by
  set z := complexCoords (p : EuclideanSpace ℝ (Fin 4)) with hz
  simp only [zeroLocus, Set.mem_ofPred_eq, eval_cusp, ← hz] at hp
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have hb : z 1 ^ 2 = (ε : ℂ) * z 0 ^ 3 := by
    refine mul_left_cancel₀ (pow_ne_zero 2 hεC) ?_
    linear_combination hp
  have hnorm : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 = 1 := by
    have hp1 : ‖(p : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
    rw [Complex.sq_norm, Complex.sq_norm, hz]
    have := EuclideanSpace.norm_sq_eq (p : EuclideanSpace ℝ (Fin 4))
    rw [hp1, Fin.sum_univ_four] at this
    simp [complexCoords, Complex.normSq_apply]
    simp [sq] at this
    linarith
  have hsq : ‖z 1‖ ^ 2 = ε * ‖z 0‖ ^ 3 := by
    have := congrArg (fun w : ℂ => ‖w‖) hb
    simpa [abs_of_pos hε] using this
  have hra : ‖z 0‖ = r := by
    have ha0 := norm_nonneg (z 0)
    rw [hsq] at hnorm
    rw [h2] at h1
    rcases lt_trichotomy ‖z 0‖ r with h | h | h
    · have a2 := pow_lt_pow_left₀ h ha0 two_ne_zero
      have a3 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h ha0 three_ne_zero) hε
      linarith
    · exact h
    · have a2 := pow_lt_pow_left₀ h hr.le two_ne_zero
      have a3 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hr.le three_ne_zero) hε
      linarith
  set θ := Complex.arg (z 0)
  have hexp : z 0 = (r : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [← hra, Complex.norm_mul_exp_arg_mul_I]
  have hcube : z 1 ^ 2 = ((s : ℂ) * Complex.exp ((3 * θ / 2 : ℝ) * Complex.I)) ^ 2 := by
    have h2c : (s : ℂ) ^ 2 = ε * (r : ℂ) ^ 3 := by exact_mod_cast h2
    rw [hb, hexp, mul_pow, mul_pow, h2c, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hcoord : ∀ a b : EuclideanSpace ℝ (Fin 4), complexCoords a = complexCoords b → a = b :=
    fun a b h => by
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [complexCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ext_iff] at h0 h1
      exact euclidean_four_ext_iff.2 ⟨h0.1, h0.2, h1.1, h1.2⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcube with h | h
  · refine ⟨θ / 2, hcoord _ _ ?_⟩
    rw [complexCoords_polar, ← hz]
    funext j
    fin_cases j
    · simpa [mul_div_cancel₀] using hexp
    · simpa [mul_div_assoc] using h
  · refine ⟨θ / 2 + Real.pi, hcoord _ _ ?_⟩
    rw [complexCoords_polar, ← hz]
    funext j
    fin_cases j
    · show z 0 = _
      rw [hexp]
      congr 1
      rw [show ((2 * (θ / 2 + Real.pi) : ℝ) : ℂ) * Complex.I =
        θ * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
        Complex.exp_two_pi_mul_I, mul_one]
    · show z 1 = _
      rw [h, ← mul_neg]
      congr 1
      rw [show ((3 * (θ / 2 + Real.pi) : ℝ) : ℂ) * Complex.I =
        (3 * θ / 2 : ℝ) * Complex.I + Real.pi * Complex.I + 2 * Real.pi * Complex.I by
          push_cast; ring, Complex.exp_add, Complex.exp_add, Complex.exp_two_pi_mul_I,
        Complex.exp_pi_mul_I]
      ring

/-- The points of the curve `(r e^{2it}, s e^{3it})` are on the cusp. -/
theorem eval_cusp_torusPoint {ε r s : ℝ} (h2 : s ^ 2 = ε * r ^ 3) (t : ℝ) :
    eval (X 1 ^ 2 - X 0 ^ 3) ((ε : ℂ) * complexCoords (torusPoint r s (2 * t) (3 * t)) 0)
      ((ε : ℂ) * complexCoords (torusPoint r s (2 * t) (3 * t)) 1) = 0 := by
  rw [eval_cusp, complexCoords_polar]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  have h2c : (s : ℂ) ^ 2 = ε * (r : ℂ) ^ 3 := by exact_mod_cast h2
  rw [h2c, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- The curve `(r e^{2it}, s e^{3it})` with non-zero radii is simple. -/
theorem torusPoint_two_three_injective {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) {a b : ℝ}
    (h : torusPoint r s (2 * a) (3 * a) = torusPoint r s (2 * b) (3 * b)) :
    ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
  obtain ⟨h1, h2⟩ := torusPoint.eq_iff.1 h
  obtain ⟨k, hk⟩ := h1.resolve_left hr
  obtain ⟨l, hl⟩ := h2.resolve_left hs
  exact exists_int_mul_two_pi_of_isCoprime (a := 2) (b := 3) (Int.isCoprime_iff_gcd_eq_one.2 rfl)
    ⟨k, by rw [← hk]; push_cast; ring⟩ ⟨l, by rw [← hl]; push_cast; ring⟩

/-- At every radius the link of the cusp is `T(3, 2)`. -/
theorem exists_isLinkAtRadius_cusp {ε : ℝ} (hε : 0 < ε) (hg : Int.gcd 3 2 = 1) :
    ∃ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsLinkAtRadius (X 1 ^ 2 - X 0 ^ 3) ε L ∧ L.Equivalent (torusKnot 3 2 hg) := by
  obtain ⟨r, s, hr, hs, h1, h2⟩ := exists_cuspRadii hε
  have hper : ∀ r s : ℝ,
      Function.Periodic (fun t => torusPoint r s (2 * t) (3 * t)) (2 * Real.pi) := fun r s => by
    simpa using torusPoint.periodic_affine r s 2 3 0 0
  have hne : ∀ r s : ℝ, 0 < r → 0 < s → ∀ t,
      deriv (fun t => torusPoint r s (2 * t) (3 * t)) t ≠ 0 := fun r s hr hs t => by
    simpa using torusPoint.deriv_affine_ne_zero hr.ne' hs.ne' (a := 2) (b := 3)
      (Or.inl two_ne_zero) 0 0 t
  let L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    Link.ofSphereCurve (fun _ t => torusPoint r s (2 * t) (3 * t))
      (fun _ => torusPoint.contDiff contDiff_const contDiff_const (by fun_prop) (by fun_prop))
      (fun _ t => torusPoint.mem_sphere _ _ h1) (fun _ => hper r s) (fun _ => hne r s hr hs)
      (fun i j a b h => ⟨Subsingleton.elim i j,
        torusPoint_two_three_injective hr.ne' hs.ne' h⟩)
  have hL : ∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) = torusPoint r s (2 * t) (3 * t) :=
    fun i t => rfl
  refine ⟨L, ⟨?_, fun i t => ?_⟩, ?_⟩
  · ext p
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
    refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨i, t, rfl⟩
      show eval _ _ _ = 0
      rw [hL]
      exact eval_cusp_torusPoint h2 t
    · obtain ⟨t, ht⟩ := exists_torusPoint_of_mem_zeroLocus_cusp hε hr h1 h2 hp
      exact ⟨0, t, Subtype.ext ((hL 0 t).trans ht.symm)⟩
  · have hγ : (fun t => (L i t : EuclideanSpace ℝ (Fin 4))) =
        fun t => torusPoint r s (2 * t) (3 * t) := funext (hL i)
    have hd : deriv (fun t => torusPoint r s (2 * t) (3 * t)) t =
        torusPoint (r * 2) (s * 3) (2 * t + Real.pi / 2) (3 * t + Real.pi / 2) :=
      (torusPoint.hasDerivAt (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
        (by simpa using (hasDerivAt_id t).const_mul (3 : ℝ))).deriv
    rw [hγ, hd, Fin.sum_univ_two]
    simp [complexCoords, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    nlinarith [Real.sin_sq_add_cos_sq (2 * t), Real.sin_sq_add_cos_sq (3 * t), mul_pos hr hr,
      mul_pos hs hs]
  · let v := Real.smoothTransition
    let R : ℝ → ℝ → ℝ := fun x u => √((1 - v u) * x ^ 2 + v u / 2)
    have hpos : ∀ x, 0 < x → ∀ u, 0 < (1 - v u) * x ^ 2 + v u / 2 := fun x hx u => by
      rcases (Real.smoothTransition.nonneg u).eq_or_lt with h | h
      · simp only [v, ← h]; nlinarith
      · have := Real.smoothTransition.le_one u
        nlinarith [sq_nonneg x]
    have hsmooth : ∀ x, 0 < x → ContDiff ℝ ∞ fun p : ℝ × ℝ => R x p.1 := fun x hx => by
      have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => v p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      exact (((contDiff_const.sub hv).mul contDiff_const).add (hv.div_const 2)).sqrt
        fun p => (hpos x hx p.1).ne'
    refine (Link.isotopic_of_sphereCurveFamily L (torusKnot 3 2 hg)
      (fun u _ t => torusPoint (R r u) (R s u) (2 * t) (3 * t))
      (fun _ => torusPoint.contDiff (hsmooth r hr) (hsmooth s hs) (by fun_prop) (by fun_prop))
      (fun u _ _ t => torusPoint.mem_sphere _ _ ?_) (fun u _ _ => hper _ _)
      (fun u _ _ => hne _ _ (Real.sqrt_pos.2 (hpos r hr u)) (Real.sqrt_pos.2 (hpos s hs u)))
      (fun u _ i j a b h => ⟨Subsingleton.elim i j, torusPoint_two_three_injective
        (Real.sqrt_pos.2 (hpos r hr u)).ne' (Real.sqrt_pos.2 (hpos s hs u)).ne' h⟩)
      (fun i t => ?_) fun i t => ?_).equivalent
    · rw [Real.sq_sqrt (hpos r hr u).le, Real.sq_sqrt (hpos s hs u).le]
      linear_combination (1 - v u) * h1
    · rw [hL]
      simp [R, v, Real.smoothTransition.zero, Real.sqrt_sq hr.le, Real.sqrt_sq hs.le]
    · show torusPoint (R r 1) (R s 1) (2 * t) (3 * t) = torusCurve 3 2 0 t
      simp [torusCurve, R, v, Real.smoothTransition.one, Int.gcd]

/-- **The link of the cusp `y² = x³` is the right-handed trefoil.** -/
theorem isSingularityLink_cusp_rightTrefoil :
    IsSingularityLink (X 1 ^ 2 - X 0 ^ 3) rightTrefoil.toSphere := by
  refine ⟨1, one_pos, fun ε hε _ => ?_⟩
  obtain ⟨L, hL, he⟩ := exists_isLinkAtRadius_cusp hε rfl
  exact ⟨L, hL,
    he.trans (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot rfl).equivalent.symm⟩

open Diagram Diagram.PD Diagram.Example in
/-- A HOMFLY polynomial takes the value `2 a⁻² - a⁻⁴ + a⁻² z²` on the right-handed trefoil, by
the skein relation at one crossing of its standard diagram. -/
theorem rightTrefoil_homflyValue {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}
    (hδ : z * δ = (a : R) - ((a⁻¹ : Rˣ) : R))
    {P : (n : ℕ) → Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : Homfly.IsHomflyPolynomial a z P) :
    P 0 rightTrefoil.toSphere =
      2 * ((a⁻¹ : Rˣ) : R) ^ 2 - ((a⁻¹ : Rˣ) : R) ^ 4 + ((a⁻¹ : Rˣ) : R) ^ 2 * z ^ 2 := by
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT a z δ hδ
  obtain ⟨P', hP', hval⟩ := Homfly.exists_isHomflyPolynomial_of_isHomflyPT h.2.2.2 hF
  have hH : F ⟨hopf, hopfOrientation⟩ =
      ((a⁻¹ : Rˣ) : R) * z + ((a⁻¹ : Rˣ) : R) ^ 2 * δ := by
    rw [← Homfly.hopfLink_mirror_value hδ hP',
      hval 1 _ ⟨_, _⟩ isDiagramOf_hopfCode_hopfLink.mirror.toSphere]
    exact (hF.invariant _ _ Fact.out Fact.out
      (Or.inl ⟨by decide, (Equiv.swap (0 : Fin 2) 1 : Fin 2 ≃ Fin 2),
        fun c : Fin 2 => if c = 0 then (1 : ZMod 4) else 3, by decide, by decide, by decide⟩)).symm
  rw [Homfly.IsHomflyPolynomial.ext h hP', rightTrefoil,
    hval 0 _ ⟨_, _⟩ isDiagramOf_trefoilCode_leftTrefoil.mirror.toSphere]
  refine (hF.invariant _ ⟨trefoilRight, trefoilRightOrientation⟩ Fact.out Fact.out
    (Or.inl ⟨by decide, Equiv.refl (Fin 3), fun _ => (0 : ZMod 4), by decide, by decide,
      by decide⟩)).trans ?_
  have h1 := hF.skein ⟨trefoilRight, trefoilRightOrientation⟩ _ _ Fact.out
    isSkeinTriple_trefoilRight
  have h2 : F ⟨trefoilRight.crossingChange (0 : Fin 3),
      trefoilRightOrientation.crossingChange (0 : Fin 3)⟩ = 1 :=
    ((hF.invariant ⟨kink, kinkOrientation⟩ _ Fact.out Fact.out
      (Or.inr ⟨_, isOrientedMove_kink_trefoilRightChanged.isOrientedReidemeisterMove_of_loops
        rfl⟩)).symm.trans
      ((hF.invariant ⟨unlink 1, unlinkOrientation 1 fun _ => true⟩ ⟨kink, kinkOrientation⟩
        Fact.out Fact.out (Or.inr ⟨_, (isOrientedMove_unknot_kink
          _).isOrientedReidemeisterMove_of_loops rfl⟩)).symm.trans (hF.unknot _ rfl rfl)))
  have h3 := hF.invariant ⟨trefoilRight.resolve (0 : Fin 3) false, trefoilRightSmoothed⟩
    ⟨hopf, hopfOrientation⟩ Fact.out Fact.out (Or.inl isoCarrying_trefoilRightSmoothed)
  have ha : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := Units.inv_mul a
  rw [h2, h3, hH] at h1
  linear_combination ((a⁻¹ : Rˣ) : R) * h1 + ((a⁻¹ : Rˣ) : R) ^ 3 * hδ +
    (((a⁻¹ : Rˣ) : R) ^ 2 - F ⟨trefoilRight, trefoilRightOrientation⟩) * ha

open LaurentPolynomial (T C) in
/-- **The reduced invariant of the link of the cusp is `a² q² + a² q⁻² - a⁴`.** -/
theorem reducedSeries_of_isSingularityLink_cusp {n : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (hL : IsSingularityLink (X 1 ^ 2 - X 0 ^ 3) L) :
    Homfly.reducedSeries L =
      HahnSeries.C (T 2) * (HahnSeries.single 2 1 + HahnSeries.single (-2) 1) -
        HahnSeries.C (T 4) := by
  obtain ⟨ε₀, hε₀, h⟩ := hL
  obtain ⟨ε₁, hε₁, h'⟩ := isSingularityLink_cusp_rightTrefoil
  have hε : 0 < min ε₀ ε₁ / 2 := by positivity
  obtain ⟨L₀, h₀, he₀⟩ := h _ hε (by linarith [min_le_left ε₀ ε₁])
  obtain ⟨L₁, h₁, he₁⟩ := h' _ hε (by linarith [min_le_right ε₀ ε₁])
  obtain rfl : n = 0 := Nat.succ_injective
    (SkeinStructure.PlaneCurve.numComponents_eq_of_carrier_eq L₀ L₁ (h₀.1.trans h₁.1.symm))
  have he : L.Equivalent rightTrefoil.toSphere := he₀.symm.trans
    ((SkeinStructure.PlaneCurve.equivalent_of_isPositiveCurve L₀ L₁ (h₀.1.trans h₁.1.symm)
      h₀.2 h₁.2).trans he₁)
  have hP : Homfly.polynomial rightTrefoil.toSphere = C (2 * T 2 - T 4) + C (T 2) * T 2 := by
    have hδ : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * (C (T (-1) - T 1) * T (-1)) =
        C (T (-1)) - C (T 1) := by
      rw [mul_left_comm, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
        mul_one, map_sub]
    refine (rightTrefoil_homflyValue (a := Homfly.laurentV⁻¹) hδ
      (Classical.choose_spec Homfly.exists_isHomflyPolynomial_laurent)).trans ?_
    show 2 * C (T 1) ^ 2 - C (T 1) ^ 4 + C (T 1) ^ 2 * T 1 ^ 2 = _
    simp only [map_sub, map_mul, map_ofNat, ← map_pow, LaurentPolynomial.T_pow]
    norm_num
  rw [Homfly.reducedSeries, show Homfly.polynomial L = Homfly.polynomial rightTrefoil.toSphere from
    (Classical.choose_spec Homfly.exists_isHomflyPolynomial_laurent).1 0 _ _ he, hP]
  simp only [map_add, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  rw [zpow_two, Units.val_mul]
  show _ + _ * ((HahnSeries.single (-1) 1 - HahnSeries.single 1 1) *
    (HahnSeries.single (-1) 1 - HahnSeries.single 1 1)) = _
  simp only [HahnSeries.C_apply, mul_add, map_sub, map_mul, map_ofNat, sub_mul, mul_sub,
    HahnSeries.single_mul_single, zero_add, mul_one]
  norm_num [HahnSeries.single_mul_single]
  ring

end PlaneCurve

end
