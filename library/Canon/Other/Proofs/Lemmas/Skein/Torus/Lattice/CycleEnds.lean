import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.CycleCurve
import Canon.Other.Proofs.Lemmas.Skein.Torus.Lattice.StaircaseLine
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedLines

/-!
# The curves of staircases

In the punctured torus the curve of a staircase is isotopic, with its framing, to the standard
line of its slope.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set

namespace Canon.Skein.Torus.Lattice.Cycle

open Mosaic (latticePoint scale)

variable {n : ℕ} (C : Cycle (sidePeriods n)) {r : ℝ → ℝ}

/-- The flat lift of the curve of a cycle in the torus is the link of its angles at height
`1 / 2`. -/
lemma flatLift_torusCurve (hn : n ≠ 0) (hr : IsRamp r) :
    (C.torusCurve hn hr).flatLift = angleLink 1 one_ne_zero (C.isAngleLink hn hr) := by
  have h2 : middleHeight = toHeight (1 / 2) := Subtype.ext (coe_toHeight (by norm_num)).symm
  unfold SimpleClosedCurve.flatLift angleLink
  congr 1
  funext i t
  show (equivTangentBundleProd ((𝓡 1).prod (𝓡 1)) Torus 𝓘(ℝ) openUnitInterval).symm
    (⟨angleMap 1 (C.angles r t), 0⟩, ⟨middleHeight, (1 : ℝ)⟩) = _
  rw [h2]
  rfl

/-- The centre of the puncture cell lies over the puncture. -/
lemma angleMap_half_sidePeriods (hn : n ≠ 0) :
    angleMap 1 (scale n • ((1 / 2 : ℝ) • latticePoint (sidePeriods n))) = puncture := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have : scale n * ((1 / 2) * (n : ℝ)) = π := by simp only [scale]; field_simp
  simp only [sidePeriods, latticePoint, Prod.smul_mk, smul_eq_mul, Int.cast_natCast, this, angleMap,
    puncture, Prod.fst_one, Prod.snd_one, one_mul]

/-- The curve of a staircase in the punctured torus is isotopic, with its framing, to the standard
line of a primitive slope `(p, q)`, which gives its translation `(n p, n q)`. -/
theorem exists_isIsotopic_puncturedLine (hn : Odd n) (hr : IsRamp r) (hC : C.IsStaircase) :
    ∃ (p q : ℤ) (h : IsCoprime p q), C.shift = (p * n, q * n) ∧
      (C.puncturedCurve hn hr).flatLift.IsIsotopic (puncturedLine p q h).flatLift := by
  have hn0 : n ≠ 0 := fun h => by simp [h] at hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hl : (C.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.length_pos.ne'
  have hscale : scale n ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hnR
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := C.shift_cong
  simp only [sidePeriods, Prod.fst_zero, Prod.snd_zero, sub_zero] at hp hq
  have hw : C.shift = (p * (sidePeriods n).1, q * (sidePeriods n).2) :=
    Prod.ext (hp.trans (mul_comm _ _)) (hq.trans (mul_comm _ _))
  obtain ⟨a, b, hF, hs⟩ := id hC
  have hpq : IsCoprime p q := isCoprime_of_shift_eq hF hs hw
  refine ⟨p, q, hpq, hw, ?_⟩
  have hN : Odd ((sidePeriods n).1) := show Odd (n : ℤ) by exact_mod_cast hn
  obtain ⟨x₀, hx₀⟩ := exists_straighten hr hN hN hC
  set W : ℝ × ℝ → ℝ × ℝ := fun x => scale n • C.straighten r x₀ x.1 (C.length * x.2) with hWdef
  have hWsmooth : ContDiff ℝ ∞ W := ((C.contDiff_straighten hr x₀).comp
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))).const_smul _
  have hlink : ∀ u ∈ Icc (0 : ℝ) 1,
      IsAngleLink (fun (_ : Fin 1) t => W (u, t)) fun _ _ => (1 / 2 : ℝ) := fun u hu => by
    obtain ⟨hinj, -, him⟩ := hx₀ u hu
    refine ⟨fun _ => hWsmooth.comp (contDiff_const.prodMk contDiff_id), fun _ => contDiff_const,
      fun _ _ => by norm_num, fun _ t => ?_, fun _ _ => rfl,
      fun i j s t hst _ => ⟨Subsingleton.elim i j, ?_⟩, fun _ t => ?_⟩
    · refine (angleMap_scale_eq_iff hn0).2 ⟨C.shift, C.shift_cong, ?_⟩
      simp only [mul_add, mul_one]
      exact C.straighten_add_length r x₀ u _
    · obtain ⟨v, hv, e⟩ := (angleMap_scale_eq_iff hn0).1 hst.symm
      obtain ⟨k, hk⟩ := hinj _ _ v hv e
      exact ⟨k, mul_left_cancel₀ hl (by rw [hk]; ring)⟩
    · have hd : HasDerivAt (fun t => W (u, t))
          (scale n • (C.length : ℝ) • deriv (C.straighten r x₀ u) (C.length * t)) t := by
        have h1 : HasDerivAt (fun x : ℝ => (C.length : ℝ) * x) C.length t := by
          simpa using (hasDerivAt_id t).const_mul (C.length : ℝ)
        exact ((((C.contDiff_straighten hr x₀).comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
          ((C.length : ℝ) * t)).hasDerivAt.scomp t h1).const_smul (scale n)
      rw [hd.deriv]
      exact smul_ne_zero hscale (smul_ne_zero hl (him _))
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, angleMap 1 (W (u, t)) ∈ punctured := by
    intro u hu t he
    obtain ⟨v, hv, e⟩ := (angleMap_scale_eq_iff hn0).1
      (show angleMap 1 (W (u, t)) = angleMap 1 (scale n • ((1 / 2 : ℝ) • latticePoint
        (sidePeriods n))) from he.trans (angleMap_half_sidePeriods hn0).symm)
    exact (hx₀ u hu).2.1 _ v hv e
  set v₀ : ℝ × ℝ := scale n • x₀ with hv₀
  have hline : ∀ t, W (1, t) = v₀ + t • ((2 * π * p, 2 * π * q) : ℝ × ℝ) := fun t => by
    simp only [W, straighten_one, hv₀, mul_div_cancel_left₀ _ hl, smul_add]
    congr 1
    simp only [latticePoint, hw, sidePeriods, Prod.smul_mk, smul_eq_mul]
    push_cast
    ext <;> simp only [scale] <;> field_simp
  have ha : ∀ t, curve (angleMap 1 v₀) p q hpq t ≠ puncture := fun t => by
    have e : curve (angleMap 1 v₀) p q hpq t = angleMap 1 (W (1, t)) := by
      rw [hline]
      simp [curve, line, angleMap, Circle.exp_add, mul_comm t]
    rw [e]
    exact hmem 1 (by simp) t
  refine Relation.EqvGen.trans _ _ _ ?_
    (restrictToPunctured_curve_isIsotopic (angleMap 1 v₀) hpq ha).flatLift
  refine isIsotopic_of_family (fun _ => 1) (fun _ => W) (fun _ _ => 1 / 2) contDiff_const
    (fun _ => hWsmooth) (fun _ => contDiff_const) (fun u _ => one_ne_zero) hlink
    (fun u hu _ t => hmem u hu t) ?_ ?_
  · refine (image_support_flatLift (C.torusCurve hn0 hr)
      fun t => C.angles_mem_punctured hn hr t).trans ?_
    rw [flatLift_torusCurve]
    simp only [support_angleLink, W, straighten_zero, angles, rounded]
    rfl
  · rw [image_support_flatLift, flatLift_curve_angleMap]
    simp only [support_angleLink, hline]

end Canon.Skein.Torus.Lattice.Cycle
