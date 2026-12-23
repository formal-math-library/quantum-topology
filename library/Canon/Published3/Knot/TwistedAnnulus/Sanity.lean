/-
Tests for the twisted annuli and their boundary links.
-/
import Canon.Published3.Knot.TwistedAnnulus
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.HopfChainWitness
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Links3.Knot.PlaneCircles

/-!
# Tests for `Published3.twistedAnnulus` and `Published3.twistedAnnulusBoundary`

* Values: without twists the annulus is the flat one with radii `1/2` and `3/2`, bounded by two
  concentric circles with opposite directions.  With one right-handed twist the boundary is the Hopf
  link.
* The core of the annulus has framing `k`, as in the source, and the two boundary components have
  linking number `-k`.
* The boundary link consists of the ends of the segments of the annulus.
* Non-examples: the boundary links for different `k` are not isotopic.
-/

namespace Published3

namespace TwistedAnnulusSanity

open scoped ContDiff Manifold
open Real (cos sin pi)

/-- Value.  The annulus without twists is flat. -/
theorem twistedAnnulus_zero :
    twistedAnnulus 0 =
      {p | p 2 = 0 ∧ 1 / 2 ≤ √(p 0 ^ 2 + p 1 ^ 2) ∧ √(p 0 ^ 2 + p 1 ^ 2) ≤ 3 / 2} := by
  ext p
  constructor
  · rintro ⟨s, t, hs, rfl⟩
    have h := abs_le.1 hs
    have e : √(bandCurve 0 s t 0 ^ 2 + bandCurve 0 s t 1 ^ 2) = 1 + s := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 + s)]
      congr 1
      simp only [bandCurve, Int.cast_zero, zero_mul, Real.cos_zero, mul_one, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (1 + s) ^ 2 * Real.sin_sq_add_cos_sq t
    refine ⟨by simp [bandCurve], ?_, ?_⟩ <;> rw [e] <;> linarith
  · rintro ⟨h2, h0, h1⟩
    obtain ⟨t, hx, hy⟩ : ∃ t, p 0 = √(p 0 ^ 2 + p 1 ^ 2) * cos t ∧
        p 1 = √(p 0 ^ 2 + p 1 ^ 2) * sin t := by
      have h := Complex.norm_eq_sqrt_sq_add_sq ⟨p 0, p 1⟩
      exact ⟨Complex.arg ⟨p 0, p 1⟩, h ▸ (Complex.norm_mul_cos_arg ⟨p 0, p 1⟩).symm,
        h ▸ (Complex.norm_mul_sin_arg ⟨p 0, p 1⟩).symm⟩
    refine ⟨√(p 0 ^ 2 + p 1 ^ 2) - 1, t, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    fin_cases i
    · simpa [bandCurve] using hx.symm
    · simpa [bandCurve] using hy.symm
    · simpa [bandCurve] using h2.symm

/-- Value.  The boundary of the annulus without twists consists of two concentric circles, the outer
one directed anticlockwise and the inner one clockwise. -/
theorem twistedAnnulusBoundary_zero (t : ℝ) :
    twistedAnnulusBoundary 0 0 t = !₂[3 / 2 * cos t, 3 / 2 * sin t, 0] ∧
      twistedAnnulusBoundary 0 1 t = !₂[1 / 2 * cos t, -(1 / 2 * sin t), 0] := by
  constructor
  · ext i
    fin_cases i <;> simp [twistedAnnulusBoundary, bandCurve] <;> norm_num
  · ext i
    fin_cases i <;> simp [twistedAnnulusBoundary, bandCurve] <;> norm_num

/-- Without twists the boundary is a trivial link, once both components have the same direction. -/
theorem isotopicB_unlink :
    ((twistedAnnulusBoundary 0).reorient ![false, true]).IsotopicB (Knot.unlink 2) := by
  refine Knot.Link.isotopicB_unlink_of_planeCircles 0 0 ![3 / 2, 1 / 2] (fun i => ?_) fun i t => ?_
  · fin_cases i <;> norm_num
  · fin_cases i
    · exact (twistedAnnulusBoundary_zero t).1.trans (by simp)
    · exact (twistedAnnulusBoundary_zero (-t)).2.trans (by simp)

/-- The boundary link consists of the ends of the segments of the annulus. -/
theorem carrier_twistedAnnulusBoundary (k : ℤ) :
    (twistedAnnulusBoundary k).carrier = {p | ∃ s t : ℝ, |s| = 1 / 2 ∧ bandCurve k s t = p} := by
  ext p
  rw [Knot.Link.mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    fin_cases i
    · exact ⟨1 / 2, t, by norm_num, rfl⟩
    · exact ⟨-(1 / 2), -t, by norm_num, rfl⟩
  · rintro ⟨s, t, hs, rfl⟩
    rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
    · exact ⟨0, t, rfl⟩
    · exact ⟨1, -t, congrArg (bandCurve k (-(1 / 2))) (neg_neg t)⟩

/-- The boundary link lies on the annulus. -/
theorem carrier_subset (k : ℤ) : (twistedAnnulusBoundary k).carrier ⊆ twistedAnnulus k := by
  rw [carrier_twistedAnnulusBoundary]
  rintro _ ⟨s, t, hs, rfl⟩
  exact ⟨s, t, hs.le, rfl⟩

/-- The core of the annulus has framing `k`: it is the linking number of the core with an edge. -/
theorem linkingIntegral_core (k : ℤ) :
    Knot.linkingIntegral Knot.unknotCurve (twistedAnnulusBoundary k 0) = 4 * pi * k := by
  have h : Knot.unknotCurve = bandCurve k 0 := by
    funext t
    ext i
    fin_cases i <;> simp [Knot.unknotCurve, bandCurve]
  rw [h]
  exact linkingIntegral_bandCurve k (by norm_num) (by norm_num) (by norm_num)

/-- The two boundary components, with the directions of the boundary, have linking number `-k`. -/
theorem linkingNumber_twistedAnnulusBoundary (k : ℤ) :
    (twistedAnnulusBoundary k).linkingNumber 0 1 = -k := by
  refine Knot.Link.linkingNumber_eq_of_linkingIntegral_eq _ (by decide) ?_
  show Knot.linkingIntegral (bandCurve k (1 / 2)) (fun t => bandCurve k (-(1 / 2)) (-t)) = _
  rw [Knot.linkingIntegral_comp_neg_right _ (periodic_bandCurve k _),
    linkingIntegral_bandCurve k (by norm_num) (by norm_num) (by norm_num)]
  push_cast
  ring

/-- The edge on the second side of the annulus with one right-handed twist, deformed through simple
closed curves that wind once around the core to a circle. -/
noncomputable def untwist (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-((1 - u) * ((1 + 1 / 2 * cos t) * cos t) + u * (1 + cos t)),
    (1 - u) * ((1 + 1 / 2 * cos t) * sin t), (1 + u) / 2 * sin t]

/-- The velocity of the deformed edge vanishes nowhere. -/
theorem deriv_untwist_ne_zero {u : ℝ} (hu : 0 ≤ u) (t : ℝ) : deriv (untwist u) t ≠ 0 := by
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have hr := (hc.const_mul (1 / 2)).const_add 1
  have hd : HasDerivAt (untwist u)
      !₂[-((1 - u) * (1 / 2 * -sin t * cos t + (1 + 1 / 2 * cos t) * -sin t) + u * -sin t),
        (1 - u) * (1 / 2 * -sin t * sin t + (1 + 1 / 2 * cos t) * cos t),
        (1 + u) / 2 * cos t] t := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact (((hr.mul hc).const_mul _).add ((hc.const_add 1).const_mul u)).neg
    · exact (hr.mul hs).const_mul _
    · exact hs.const_mul _
  rw [hd.deriv]
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  simp at h0 h2
  have h3 : cos t = 0 := h2.resolve_left (by linarith)
  rw [h3] at h0
  have := Real.sin_sq_add_cos_sq t
  rw [h3] at this
  nlinarith

/-- The deformed edges are simple. -/
theorem untwist_injective {u s t : ℝ} (hu : 0 ≤ u) (h : untwist u s = untwist u t) :
    ∃ k : ℤ, s - t = k * (2 * pi) := by
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  simp [untwist] at h0 h2
  have hs : sin s = sin t := h2.resolve_right (by linarith)
  refine Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq ?_ hs
  have h3 := Real.sin_sq_add_cos_sq s
  rw [hs] at h3
  linear_combination -h0 - (1 - u) / 2 * (h3 - Real.sin_sq_add_cos_sq t)

/-- The deformed edges do not meet the core. -/
theorem unknotCurve_ne_untwist {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (s t : ℝ) :
    Knot.unknotCurve s ≠ untwist u t := by
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 := congrFun (congrArg WithLp.ofLp h) 1
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  simp [untwist, Knot.unknotCurve] at h0 h1 h2
  have hs : sin t = 0 := h2.resolve_left (by linarith [hu.1])
  rw [hs] at h1
  have h3 := Real.sin_sq_add_cos_sq s
  rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hc | hc <;> rw [h0, h1, hc] at h3 <;>
    nlinarith [hu.1, hu.2]

/-- **The Hopf link.**  The boundary of the annulus with one right-handed twist is the Hopf link
whose components have linking number `-1`. -/
theorem isotopicB_hopfLink : (twistedAnnulusBoundary 1).IsotopicB Knot.hopfLink := by
  have hU : ContDiff ℝ ∞ fun p : ℝ × ℝ => untwist p.1 p.2 := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp [untwist] <;> fun_prop
  have hper : ∀ u, Function.Periodic (untwist u) (2 * pi) := fun u t => by simp [untwist]
  let M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
    Knot.Link.ofContDiff ![Knot.unknotCurve, untwist 0]
      (fun i => by
        fin_cases i
        · exact Knot.contDiff_unknotCurve
        · exact hU.comp (contDiff_const.prodMk contDiff_id))
      (fun i => by
        fin_cases i
        · exact Knot.periodic_unknotCurve
        · exact hper 0)
      (fun i t => by
        fin_cases i
        · exact Knot.deriv_unknotCurve_ne_zero t
        · exact deriv_untwist_ne_zero le_rfl t)
      (fun i j s t h => by
        fin_cases i <;> fin_cases j
        · exact ⟨rfl, Knot.unknotCurve_injective h⟩
        · exact absurd h (unknotCurve_ne_untwist (by simp) s t)
        · exact absurd h.symm (unknotCurve_ne_untwist (by simp) t s)
        · exact ⟨rfl, untwist_injective le_rfl h⟩)
  have hB := contDiff_bandCurve 1
  have h1 : (twistedAnnulusBoundary 1).IsotopicB M := by
    have hs : ∀ u ∈ Set.Icc (0 : ℝ) 1, |(1 - u) / 2| ≤ 1 / 2 := fun u hu =>
      abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine Knot.Link.isotopic_of_curveFamily _ _
      (fun u => ![bandCurve 1 ((1 - u) / 2), fun t => bandCurve 1 (-(1 / 2)) (-(t + pi * u))])
      (fun i => ?_) (fun u hu i => ?_) (fun u hu i t => ?_) (fun u hu i j s t h => ?_)
      (fun i t => ?_) (fun i t => ?_)
    · fin_cases i
      · exact hB.comp (((contDiff_const.sub contDiff_fst).div_const 2).prodMk contDiff_snd)
      · exact hB.comp (contDiff_const.prodMk
          (contDiff_snd.add (contDiff_const.mul contDiff_fst)).neg)
    · fin_cases i
      · exact periodic_bandCurve 1 _
      · intro t
        have := (periodic_bandCurve 1 (-(1 / 2))).sub_eq (-(t + pi * u))
        rwa [show -(t + pi * u) - 2 * pi = -(t + 2 * pi + pi * u) by ring] at this
    · fin_cases i
      · exact deriv_bandCurve_ne_zero 1 (hs u hu) t
      · show deriv (fun t => bandCurve 1 (-(1 / 2)) (-(t + pi * u))) t ≠ 0
        rw [deriv_comp_add_const (f := fun t => bandCurve 1 (-(1 / 2)) (-t)), deriv_comp_neg]
        exact neg_ne_zero.2 (deriv_bandCurve_ne_zero 1 (by norm_num) _)
    · fin_cases i <;> fin_cases j
      · exact ⟨rfl, (bandCurve_injective 1 (hs u hu) (hs u hu) h).2⟩
      · linarith [(bandCurve_injective 1 (hs u hu) (by norm_num) h).1, hu.2]
      · linarith [(bandCurve_injective 1 (by norm_num) (hs u hu) h).1, hu.2]
      · obtain ⟨m, hm⟩ := (bandCurve_injective 1 (by norm_num) (by norm_num) h).2
        exact ⟨rfl, -m, by push_cast; linear_combination -hm⟩
    · fin_cases i <;> simp [twistedAnnulusBoundary]
    · fin_cases i
      · show bandCurve 1 ((1 - 1) / 2) t = Knot.unknotCurve t
        ext j
        fin_cases j <;> simp [bandCurve, Knot.unknotCurve]
      · have hc : cos (-pi + -t) = -cos t := by
          rw [← neg_add, Real.cos_neg, add_comm, Real.cos_add_pi]
        have hn : sin (-pi + -t) = sin t := by
          rw [← neg_add, Real.sin_neg, add_comm, Real.sin_add_pi, neg_neg]
        show bandCurve 1 (-(1 / 2)) (-(t + pi * 1)) = untwist 0 t
        ext j
        fin_cases j <;> simp [bandCurve, untwist, hc, hn]
  have h2 : M.IsotopicB (Knot.HopfChainWitness.pair pi 1 one_pos one_lt_two) := by
    refine Knot.Link.isotopic_of_curveFamily _ _ (fun u => ![Knot.unknotCurve, untwist u])
      (fun i => ?_) (fun u hu i => ?_) (fun u hu i t => ?_) (fun u hu i j s t h => ?_)
      (fun i t => ?_) (fun i t => ?_)
    · fin_cases i
      · exact Knot.contDiff_unknotCurve.comp contDiff_snd
      · exact hU
    · fin_cases i
      · exact Knot.periodic_unknotCurve
      · exact hper u
    · fin_cases i
      · exact Knot.deriv_unknotCurve_ne_zero t
      · exact deriv_untwist_ne_zero hu.1 t
    · fin_cases i <;> fin_cases j
      · exact ⟨rfl, Knot.unknotCurve_injective h⟩
      · exact absurd h (unknotCurve_ne_untwist hu s t)
      · exact absurd h.symm (unknotCurve_ne_untwist hu t s)
      · exact ⟨rfl, untwist_injective hu.1 h⟩
    · fin_cases i <;> rfl
    · fin_cases i
      · rfl
      · show untwist 1 t = Knot.HopfChainWitness.meridian pi 1 t
        ext j
        fin_cases j <;> simp [untwist, Knot.HopfChainWitness.meridian]
  exact (h1.trans h2).trans (Knot.HopfChainWitness.pair_isotopic_hopfLink pi one_pos one_lt_two)

/-- Non-examples.  Different numbers of twists give links that are not isotopic. -/
theorem not_isotopicB {k l : ℤ} (h : k ≠ l) :
    ¬ (twistedAnnulusBoundary k).IsotopicB (twistedAnnulusBoundary l) := fun e => h (by
  have := e.linkingNumber_eq 0 1
  rw [linkingNumber_twistedAnnulusBoundary, linkingNumber_twistedAnnulusBoundary] at this
  exact neg_injective this)

end TwistedAnnulusSanity

end Published3
