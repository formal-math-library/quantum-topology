import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.CycleEnds
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.SquareCircle
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedBoundary

/-!
# The curves of squares

In the skein algebra of the punctured torus the curve of a square is the peripheral loop when its
cell holds the puncture, and a trivial circle, worth `-A² - A⁻²`, when it does not.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.Torus.Lattice

open Mosaic (latticePoint scale)

variable {n : ℕ}

/-- For `n ≥ 3` the scale is positive and less than three. -/
lemma scale_mem (hn : 3 ≤ n) : 0 < scale n ∧ scale n < 3 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨div_pos two_pi_pos (by linarith), ?_⟩
  rw [scale, div_lt_iff₀ (by linarith)]
  linarith [pi_lt_four]

/-- Every unit vector is one of the unit vectors along a frame. -/
lemma IsFrame.exists_frameCircle {e f : ℤ × ℤ} (hF : IsFrame e f) {a b : ℝ}
    (h : a ^ 2 + b ^ 2 = 1) : ∃ φ, frameCircle e f φ = (a, b) := by
  obtain ⟨θ, h1, h2⟩ := exists_circle_param (a := realDot e ((a, b) : ℝ × ℝ) / 8)
    (b := realDot f ((a, b) : ℝ × ℝ) / 8) (by
      have := hF.realDot_sq ((a, b) : ℝ × ℝ)
      simp only at this
      rw [h] at this
      linear_combination this / 64)
  refine ⟨θ, hF.ext_realDot ?_ ?_⟩
  · rw [(hF.realDot_frameCircle θ).1]; linarith
  · rw [(hF.realDot_frameCircle θ).2]; linarith

/-- The unit vectors along a frame are unit vectors. -/
lemma IsFrame.frameCircle_sq {e f : ℤ × ℤ} (hF : IsFrame e f) (φ : ℝ) :
    (frameCircle e f φ).1 ^ 2 + (frameCircle e f φ).2 ^ 2 = 1 := by
  rw [← hF.realDot_sq, (hF.realDot_frameCircle φ).1, (hF.realDot_frameCircle φ).2, neg_sq, neg_sq,
    Real.cos_sq_add_sin_sq]

/-- The square window of half side `1 / 4` lattice steps about a point. -/
def circleWindow (hn : 3 ≤ n) (c : ℝ × ℝ) : Window where
  centre := scale n • c
  fstEdge := (scale n / 4, 0)
  sndEdge := (0, scale n / 4)
  det_pos := by
    have := (scale_mem hn).1
    simp only [mul_zero, sub_zero]
    positivity
  small_fst := by
    simp only [abs_zero, add_zero]
    rw [abs_of_pos (div_pos (scale_mem hn).1 (by norm_num))]
    linarith [(scale_mem hn).2]
  small_snd := by
    simp only [abs_zero, zero_add]
    rw [abs_of_pos (div_pos (scale_mem hn).1 (by norm_num))]
    linarith [(scale_mem hn).2]

/-- The angles in the square window, in lattice units. -/
lemma circleWindow_angles (hn : 3 ≤ n) (c : ℝ × ℝ) (x y : ℝ) :
    (circleWindow hn c).angles x y = scale n • (c + ((x / 4, y / 4) : ℝ × ℝ)) := by
  simp only [Window.angles, circleWindow, Prod.smul_mk, smul_eq_mul, mul_zero, smul_add]
  ext <;> simp <;> ring

namespace Cycle

variable (C : Cycle (sidePeriods n)) {r : ℝ → ℝ} {R : Type*} [CommRing R] (A : Rˣ)

/-- In the punctured torus the curve of a square has the class of the peripheral loop or that of
a trivial circle. -/
theorem mk_puncturedCurve_square (hn : Odd n) (hn3 : 3 ≤ n) (hr : IsRamp r) (hC : C.IsSquare) :
    SkeinAlgebra.mk puncturedOrientation R A (C.puncturedCurve hn hr).flatLift =
        puncturedClass A boundaryLoop ∨
      SkeinAlgebra.mk puncturedOrientation R A (C.puncturedCurve hn hr).flatLift =
        -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • (1 : SkeinAlgebra puncturedOrientation R A) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨hs0, hs3⟩ := scale_mem hn3
  have hl : (C.length : ℝ) = 4 := by rw [hC.1]; norm_num
  obtain ⟨e, f, hF, h1, h2, h3⟩ := hC.exists_frame
  set c := latticePoint (C.point 0) + (1 / 2 : ℝ) • latticePoint (e + f) with hc
  have hρ : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := by norm_num
  set W : ℝ × ℝ → ℝ × ℝ := fun x =>
    scale n • (c + C.roundSquare r e f (1 / 8) c x.1 (C.length * x.2))
  have hW : ContDiff ℝ ∞ W := (contDiff_const.add ((C.contDiff_roundSquare hr e f _ c).comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)))).const_smul _
  have hW0 : ∀ t, W (0, t) = C.angles r t := fun t => by
    simp only [W, roundSquare, sub_zero, one_smul, zero_smul, add_zero, add_sub_cancel, angles]
  have hW1 : ∀ t, W (1, t) =
      scale n • (c + (1 / 8 : ℝ) • frameCircle e f (π / 2 * (C.length * t + 1 / 2))) := fun t => by
    simp [W, roundSquare]
  have hlink : ∀ u ∈ Icc (0 : ℝ) 1,
      IsAngleLink (fun (_ : Fin 1) t => W (u, t)) fun _ _ => (1 / 2 : ℝ) := fun u hu => by
    obtain ⟨hinj, -, him⟩ := C.roundSquare_spec (by omega) hr hC hF h1 h2 h3 hρ hu hc
    refine ⟨fun _ => hW.comp (contDiff_const.prodMk contDiff_id), fun _ => contDiff_const,
      fun _ _ => by norm_num, fun _ t => ?_, fun _ _ => rfl,
      fun i j s t hst _ => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
    · simp only [W, hl, mul_add, mul_one, C.roundSquare_add_four hC]
    · obtain ⟨v, hv, ev⟩ := (angleMap_scale_eq_iff hn0).1 hst.symm
      simp only [add_assoc, add_right_inj] at ev
      obtain ⟨q, hq⟩ := hinj _ _ v hv ev
      rw [hl] at hq
      exact ⟨q, by linarith⟩
    · have hd : HasDerivAt (fun t => W (u, t))
          (scale n • (C.length : ℝ) • deriv (C.roundSquare r e f (1 / 8) c u) (C.length * t))
          t := by
        have h1 : HasDerivAt (fun x : ℝ => (C.length : ℝ) * x) C.length t := by
          simpa using (hasDerivAt_id t).const_mul (C.length : ℝ)
        exact (((((C.contDiff_roundSquare hr e f _ c).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          ((C.length : ℝ) * t)).hasDerivAt.scomp t h1).const_add c).const_smul (scale n)
      rw [hd.deriv]
      exact smul_ne_zero hs0.ne' (smul_ne_zero (by rw [hl]; norm_num) (him _))
  -- the centre differs from every centre over the puncture by a lattice point
  obtain ⟨d, hd⟩ : ∃ d : ℤ × ℤ,
      c = (1 / 2 : ℝ) • latticePoint (sidePeriods n) + latticePoint d := by
    obtain ⟨m, hm⟩ := hn
    have key : ∃ d : ℤ × ℤ, e.1 + f.1 = n + 2 * (d.1 - (C.point 0).1) ∧
        e.2 + f.2 = n + 2 * (d.2 - (C.point 0).2) := by
      obtain ⟨he, hf, h0⟩ := hF
      refine ⟨((C.point 0).1 + (e.1 + f.1 - n) / 2, (C.point 0).2 + (e.2 + f.2 - n) / 2), ?_⟩
      rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
        first
        | (simp at h0; done)
        | (simp; omega)
    obtain ⟨d, k1, k2⟩ := key
    refine ⟨d, ?_⟩
    have q1 : ((e.1 : ℝ) + f.1) = n + 2 * (d.1 - (C.point 0).1) := by exact_mod_cast k1
    have q2 : ((e.2 : ℝ) + f.2) = n + 2 * (d.2 - (C.point 0).2) := by exact_mod_cast k2
    rw [hc]
    simp only [latticePoint, sidePeriods, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul,
      Prod.mk_add_mk, Prod.mk.injEq]
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, angleMap 1 (W (u, t)) ∈ punctured := fun u hu t he => by
    obtain ⟨v, -, ev⟩ := (angleMap_scale_eq_iff hn0).1
      (show angleMap 1 (W (u, t)) = angleMap 1 (scale n • ((1 / 2 : ℝ) • latticePoint
        (sidePeriods n))) from he.trans (angleMap_half_sidePeriods hn0).symm)
    refine (C.roundSquare_spec (by omega) hr hC hF h1 h2 h3 hρ hu hc).2.1
      (C.length * t) (v - d) ?_
    rw [latticePoint_sub]
    rw [hd, add_assoc, add_right_inj] at ev
    rw [← ev, hd, add_sub_cancel_left]
  have hstart : tangentMap torusModel torusModel puncturedInclusion ''
      (C.puncturedCurve hn hr).flatLift.support =
        (angleLink 1 one_ne_zero (hlink 0 (by simp))).support := by
    refine (image_support_flatLift (C.torusCurve hn0 hr)
      fun t => C.angles_mem_punctured hn hr t).trans ?_
    rw [flatLift_torusCurve]
    simp only [support_angleLink, hW0]
  by_cases hblock : Cong (sidePeriods n) d 0
  · -- the loop round the puncture
    left
    have hR : scale n / 8 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
    refine (SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ ?_).trans
      (SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ (puncturedLoop_isIsotopic hR).flatLift)
    refine isIsotopic_of_family (fun _ => 1) (fun _ => W) (fun _ _ => 1 / 2) contDiff_const
      (fun _ => hW) (fun _ => contDiff_const) (fun u _ => one_ne_zero) hlink
      (fun u hu _ t => hmem u hu t) hstart ?_
    have hpt : ∀ a b : ℝ, angleMap 1 (scale n • (c + (1 / 8 : ℝ) • ((a, b) : ℝ × ℝ))) =
        (Circle.exp (π + scale n / 8 * a), Circle.exp (π + scale n / 8 * b)) := fun a b => by
      have hs : scale n * (1 / 2 * (n : ℝ)) = π := by
        have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
        simp only [scale]; field_simp
      have : angleMap 1 (scale n • (c + (1 / 8 : ℝ) • ((a, b) : ℝ × ℝ))) = angleMap 1
          (scale n • ((1 / 2 : ℝ) • latticePoint (sidePeriods n) + ((a / 8, b / 8) : ℝ × ℝ))) :=
        (angleMap_scale_eq_iff hn0).2 ⟨d, hblock, by
          rw [hd]
          simp only [Prod.smul_mk, smul_eq_mul, one_div]
          ext <;> simp <;> ring⟩
      rw [this]
      simp only [latticePoint, sidePeriods, Prod.smul_mk, smul_eq_mul, smul_add, angleMap,
        Prod.fst_add, Prod.snd_add, Int.cast_natCast, hs, Prod.fst_one, Prod.snd_one, one_mul]
      congr 1 <;> congr 1 <;> ring
    ext x
    simp only [FramedLink.support, image_iUnion, mem_iUnion, ← range_comp,
      mem_range, Function.comp_apply]
    have hband : ∀ t, tangentMap torusModel torusModel puncturedInclusion
        ((puncturedLoop (scale n / 8) hR).flatBand t) =
          framedPoint 1 (π + scale n / 8 * Real.cos (2 * π * t),
            π + scale n / 8 * Real.sin (2 * π * t)) (1 / 2) := fun t => by
      simp only [tangentMap, SimpleClosedCurve.flatBand, equivTangentBundleProd, framedPoint]
      refine Bundle.TotalSpace.ext (Prod.ext ?_ (Subtype.ext ?_)) (heq_of_eq ?_)
      · show roundLoop (scale n / 8) t = angleMap 1 _
        simp [roundLoop, angleMap]
      · exact (coe_toHeight (by norm_num)).symm
      · rw [puncturedInclusion, mfderiv_prodMap ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
          (by simp)) mdifferentiableAt_id, mfderiv_id]
        show (mfderiv ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) (Subtype.val : punctured → Torus)
          _ 0, (1 : ℝ)) = ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (1 : ℝ))
        exact Prod.ext (map_zero _) rfl
    constructor
    · rintro ⟨i, t, rfl⟩
      obtain ⟨φ, hφ⟩ := hF.exists_frameCircle (Real.cos_sq_add_sin_sq (2 * π * t))
      refine ⟨(0 : Fin 1), (2 * φ / π - 1 / 2) / 4, ?_⟩
      refine Eq.trans (framedPoint_congr ?_) (hband t).symm
      dsimp only
      rw [hW1, hl, show π / 2 * (4 * ((2 * φ / π - 1 / 2) / 4) + 1 / 2) = φ by field_simp; ring,
        hφ, hpt]
      simp [angleMap]
    · rintro ⟨i, t, rfl⟩
      set φ := π / 2 * ((C.length : ℝ) * t + 1 / 2)
      obtain ⟨θ, h4, h5⟩ := exists_circle_param (a := (frameCircle e f φ).1 / 8)
        (b := (frameCircle e f φ).2 / 8) (by linear_combination (hF.frameCircle_sq φ) / 64)
      refine ⟨(0 : Fin 1), (θ + π) / (2 * π), ?_⟩
      refine (hband _).trans (framedPoint_congr ?_)
      dsimp only
      rw [hW1, show frameCircle e f φ = ((frameCircle e f φ).1, (frameCircle e f φ).2) from rfl,
        hpt, mul_div_cancel₀ _ two_pi_pos.ne', Real.cos_add_pi, Real.sin_add_pi,
        show (frameCircle e f φ).1 = -Real.cos θ by linarith,
        show (frameCircle e f φ).2 = -Real.sin θ by linarith]
      simp [angleMap]
  · -- a trivial circle
    right
    set w := circleWindow hn3 c
    have hz : ∀ (x y : ℝ × ℝ) (v : ℤ × ℤ), |x.1| + |y.1| < 1 → |x.2| + |y.2| < 1 →
        c + x = c + y + latticePoint v → v = 0 ∧ x = y := fun x y v hx hy he => by
      rw [add_assoc c y, add_right_inj] at he
      have hv : v = 0 := by
        have h := Mosaic.eq_of_latticePoint (v := 0) (w := v) (x := x) (y := y)
          (by rw [he]; simp [latticePoint, add_comm]) hx hy
        exact h.symm
      subst hv
      exact ⟨rfl, by rwa [show latticePoint (0 : ℤ × ℤ) = 0 by simp [latticePoint, Prod.ext_iff],
        add_zero] at he⟩
    have hsmall : ∀ φ, |(1 / 8 : ℝ) * (frameCircle e f φ).1| ≤ 1 / 8 ∧
        |(1 / 8 : ℝ) * (frameCircle e f φ).2| ≤ 1 / 8 := fun φ => by
      have := hF.frameCircle_sq φ
      constructor <;> rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] <;>
        refine mul_le_of_le_one_right (by norm_num) (abs_le_one_iff_mul_self_le_one.2 ?_) <;>
        nlinarith [sq_nonneg (frameCircle e f φ).1, sq_nonneg (frameCircle e f φ).2]
    have hin : ∀ p ∈ modelBox, (w.angles (p 0) (p 1), Window.height (p 2)) ∈
        coverSet (fun (_ : Fin 1) t => W (1, t)) (fun _ _ => (1 / 2 : ℝ)) ↔ p ∈ unknotModel := by
      intro p hp
      have p0 : |p 0| < 1 := hp 0
      have p1 : |p 1| < 1 := hp 1
      simp only [coverSet, mem_ofPred_eq, unknotModel, circleWindow_angles, w, hW1,
        Fin.exists_fin_one, exists_and_right, height_eq_half_iff]
      refine and_congr_left fun _ => ⟨fun ⟨t, ht⟩ => ?_, fun hcirc => ?_⟩
      · obtain ⟨v, -, ev⟩ := (angleMap_scale_eq_iff hn0).1 ht
        obtain ⟨s1, s2⟩ := hsmall (π / 2 * ((C.length : ℝ) * t + 1 / 2))
        obtain ⟨-, hp'⟩ := hz _ _ v (by simp [abs_div] at s1 ⊢; linarith)
          (by simp [abs_div] at s2 ⊢; linarith) ev
        have q1 : p 0 = 1 / 2 * (frameCircle e f (π / 2 * ((C.length : ℝ) * t + 1 / 2))).1 := by
          have := congrArg Prod.fst hp'
          simp only [Prod.smul_fst, smul_eq_mul] at this
          linarith
        have q2 : p 1 = 1 / 2 * (frameCircle e f (π / 2 * ((C.length : ℝ) * t + 1 / 2))).2 := by
          have := congrArg Prod.snd hp'
          simp only [Prod.smul_snd, smul_eq_mul] at this
          linarith
        rw [q1, q2]
        linear_combination (hF.frameCircle_sq (π / 2 * ((C.length : ℝ) * t + 1 / 2))) / 4
      · obtain ⟨φ, hφ⟩ := hF.exists_frameCircle (a := 2 * p 0) (b := 2 * p 1)
          (by linear_combination 4 * hcirc)
        refine ⟨(2 * φ / π - 1 / 2) / 4, ?_⟩
        rw [hl, show π / 2 * (4 * ((2 * φ / π - 1 / 2) / 4) + 1 / 2) = φ by field_simp; ring, hφ]
        congr 3
        ext <;> simp <;> ring
    have hall : ∀ (i : Fin 1) t, (W (1, t), (1 / 2 : ℝ)) ∈ w.boxSet := fun i t => by
      obtain ⟨s1, s2⟩ := hsmall (π / 2 * ((C.length : ℝ) * t + 1 / 2))
      refine ⟨!₂[1 / 2 * (frameCircle e f (π / 2 * ((C.length : ℝ) * t + 1 / 2))).1,
        1 / 2 * (frameCircle e f (π / 2 * ((C.length : ℝ) * t + 1 / 2))).2, 0], fun k => ?_, ?_,
        by simp [Window.height]⟩
      · fin_cases k <;> simp [abs_mul] at s1 s2 ⊢ <;> linarith
      · simp only [hW1, circleWindow_angles, w]
        congr 3
        ext <;> simp <;> ring
    have hw : ∀ p, angleMap 1 (w.planeMap p).1 ∈ punctured := fun p he => by
      rw [show (w.planeMap p).1 = w.angles (squash (p 0)) (squash (p 1)) from rfl,
        circleWindow_angles] at he
      obtain ⟨v, hv, ev⟩ := (angleMap_scale_eq_iff hn0).1
        (show angleMap 1 (scale n • (c + ((squash (p 0) / 4, squash (p 1) / 4) : ℝ × ℝ))) =
          angleMap 1 (scale n • ((1 / 2 : ℝ) • latticePoint (sidePeriods n))) from
            he.trans (angleMap_half_sidePeriods hn0).symm)
      have := squash_abs_lt (p 0)
      have := squash_abs_lt (p 1)
      obtain ⟨hvd, -⟩ := hz ((squash (p 0) / 4, squash (p 1) / 4) : ℝ × ℝ) 0 (v - d)
        (by simp [abs_div]; linarith) (by simp [abs_div]; linarith)
        (by rw [ev, hd, latticePoint_sub]; abel)
      exact hblock (sub_eq_zero.1 hvd ▸ hv)
    have hK : IsTrivialCircleExtension (thickeningOrientation puncturedOrientation)
        (FramedLink.emptyLink torusModel (punctured × openUnitInterval))
        (puncturedLink (1 / 8) (by norm_num) (hlink 1 (by simp))
          fun _ t => hmem 1 (by simp) t) := by
      refine ⟨liftChart w, isPositiveEmbedding_liftChart hw, ?_⟩
      have h := agreesWith_puncturedLink hw (hlink 1 (by simp)) (fun _ t => hmem 1 (by simp) t)
        (Window.agreesWith_angleLink (hlink 1 (by simp)) (P := ∅) hin fun v z _ hb =>
          iff_of_false (fun ⟨i, t, hv', hz'⟩ => hb (by
            obtain ⟨p, hp, hp', hpz⟩ := hall i t
            exact ⟨p, hp, hv'.trans hp', hz'.trans hpz⟩)) (notMem_empty _))
      simpa [FramedLink.support, FramedLink.emptyLink] using h
    refine (SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ ?_).trans
      (SkeinModule.mk_trivialCircleExtension hK)
    refine isIsotopic_of_family (fun u => (1 - u) + u / 8) (fun _ => W) (fun _ _ => 1 / 2)
      (by fun_prop) (fun _ => hW) (fun _ => contDiff_const)
      (fun u hu => by nlinarith [hu.1, hu.2]) hlink (fun u hu _ t => hmem u hu t) ?_ ?_
    · rw [hstart]
      simp only [support_angleLink, sub_zero, zero_div, add_zero]
    · rw [image_support_puncturedLink]
      simp only [support_angleLink, sub_self, zero_add]

end Cycle

end Canon.Skein.Torus.Lattice
