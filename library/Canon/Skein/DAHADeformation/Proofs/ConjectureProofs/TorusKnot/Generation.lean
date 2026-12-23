/-
The meridian skeins span the skein module of the (4, 3) torus knot exterior as a module.
-/
import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Other.Proofs.Lemmas.Skein.Diagram.TrivialLoop
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Generation
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.CurveClassification
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.GeneralPosition
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.SideRotation

/-!
# The side skeins generate over the meridian

The three boundary loops generate the skein algebra of the twice-punctured disc; two of them
become the bands beside the torus of the knot and the third the meridian.

## Main results

* `ConjectureProofs.DAHA.span_meridian_torusKnotSkein_eq_top`.
-/

open Set Function Metric Skein Skein.QuantumTorus
open scoped Real Manifold ContDiff

noncomputable section

namespace ConjectureProofs.DAHA

/-- The twice-punctured disc. -/
private abbrev Disc2 := Canon.Skein.twicePuncturedDisc

/-- The model of the disc times the line. -/
private abbrev slabModel :=
  ModelWithCorners.prod (modelWithCornersSelf ℝ (ℝ × ℝ)) (modelWithCornersSelf ℝ ℝ)

variable (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) Disc2) (A : ℂˣ)

/-- The skein of a curve in the other part of the library, in this one. -/
theorem skeinAlgebraEquiv_flatLift (γ : Canon.SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) Disc2) :
    OtherBridge.skeinAlgebraEquiv ℂ A o (by simp)
        (Canon.SkeinAlgebra.mk o.toOther ℂ A γ.flatLift) = curveClass o ℂ A γ.range :=
  OtherBridge.algEquivOfThickens_skein o _ _ γ

/-- Circles joined by a smooth family of circles of the disc have the same class. -/
theorem curveClass_discCircle_eq (c R : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (hR : ContDiff ℝ ∞ R)
    (h : ∀ u, IsDiscCircle (c u) (R u)) :
    curveClass o ℂ A (discCircle (c 0) (R 0)) = curveClass o ℂ A (discCircle (c 1) (R 1)) := by
  rw [← range_discLoop (h 0), ← range_discLoop (h 1), ← skeinAlgebraEquiv_flatLift,
    ← skeinAlgebraEquiv_flatLift]
  refine congrArg _ (Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ ℂ A
    (Canon.SimpleClosedCurve.IsIsotopic.flatLift ⟨fun u => discLoop (h u), ?_, rfl, rfl⟩))
  refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
  exact (((hc.comp contDiff_fst).add ((hR.comp contDiff_fst).mul (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_snd)))).contMDiff.prodMk_space
      ((hR.comp contDiff_fst).mul (Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_snd))).contMDiff).comp
    ((contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (M := ℝ) (N := ℝ)).prodMk_space contMDiff_snd)

/-- The centres of the circles over the two levels. -/
def levelCentre : Fin 2 → ℝ := ![-104 / 413, -7 / 4]

/-- The radii of the circles over the two levels. -/
def circleRadius : Fin 2 → ℝ := ![1520 / 413, 5 / 4]

/-- The curve over a level runs over its circle. -/
theorem range_levelCurve (i : Fin 2) :
    range (levelCurve i) = discCircle (levelCentre i) (circleRadius i) := by
  obtain ⟨hρ0, hρ1, -⟩ := bookLevel_mem i
  have hR0 : 0 < circleRadius i := by fin_cases i <;> norm_num [circleRadius]
  have key : ∀ p : Disc2, ‖discRatio (discPlane p)‖ = bookLevel i ↔
      ‖discPlane p - levelCentre i‖ = circleRadius i := fun p => by
    have h4 := (discPlane_mem p).1
    have h8 := add_eight_ne_zero h4
    rw [discRatio, norm_div, div_eq_iff (norm_ne_zero_iff.2 h8),
      ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hρ0.le (norm_nonneg _)),
      ← sq_eq_sq₀ (norm_nonneg _) hR0.le, mul_pow, Complex.sq_norm, Complex.sq_norm,
      Complex.sq_norm]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals
      simp [Complex.normSq_apply, discPlane, bookLevel, levelCentre, circleRadius]
      constructor <;> intro h <;> linarith
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨s, rfl⟩
    refine (key _).1 ?_
    rw [discRatio_levelCurve, norm_mul, norm_page, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le]
  · have hn := (key p).2 hp
    set v := discRatio (discPlane p)
    refine ⟨-v.arg / (2 * π), Subtype.ext ?_⟩
    have e : (bookLevel i : ℂ) * page (-(2 * π * (-v.arg / (2 * π)))) = v := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', neg_neg, ← hn, page]
      exact Complex.norm_mul_exp_arg_mul_I v
    show ((discRatioInv _).re, (discRatioInv _).im) = _
    rw [e, discRatioInv_discRatio (discPlane_mem p).1]
    rfl

/-- The points of the circles over the levels stay away from the puncture `2`. -/
theorem one_lt_norm_levelCurve (i : Fin 2) (s : ℝ) : 1 < ‖discPlane (levelCurve i s) - 2‖ := by
  have hp : levelCurve i s ∈ range (levelCurve i) := mem_range_self s
  rw [range_levelCurve] at hp
  have hp' : ‖discPlane (levelCurve i s) - levelCentre i‖ = circleRadius i := hp
  have h1 := norm_sub_le_norm_sub_add_norm_sub ((levelCentre i : ℂ)) (discPlane (levelCurve i s)) 2
  rw [norm_sub_rev (levelCentre i : ℂ) (discPlane _), hp',
    show ((levelCentre i : ℂ) - 2) = ((levelCentre i - 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 := norm_sub_le_norm_sub_add_norm_sub (discPlane (levelCurve i s)) 2 (levelCentre i : ℂ)
  rw [hp', show (2 - (levelCentre i : ℂ)) = ((2 - levelCentre i : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs] at h2
  fin_cases i <;> norm_num [levelCentre, circleRadius] at h1 h2 ⊢ <;> linarith

/-- The class of the loop over a level. -/
def sideClass (i : Fin 2) : SkeinModule (thickenedOrientation o) ℂ A :=
  curveClass o ℂ A (discCircle (levelCentre i) (circleRadius i))

/-- The class of the loop around the puncture of the knot. -/
def meridianClass : SkeinModule (thickenedOrientation o) ℂ A :=
  curveClass o ℂ A (discCircle 2 1)

/-- Every small circle around the puncture of the knot has the same class. -/
theorem curveClass_discCircle_two {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    curveClass o ℂ A (discCircle 2 r) = meridianClass o A := by
  have h := curveClass_discCircle_eq o A (fun _ => 2)
    (fun u => (1 - turnStep u) * r + turnStep u) contDiff_const
    (by unfold turnStep; fun_prop) (fun u => by
      obtain ⟨h0, h1⟩ := turnStep_mem u
      have hp : 0 < (1 - turnStep u) * r + turnStep u := by nlinarith
      have hl : (1 - turnStep u) * r + turnStep u ≤ 1 := by nlinarith
      exact ⟨hp, by rw [abs_of_pos two_pos]; linarith, by simpa using hp.ne,
        by norm_num; linarith⟩)
  simpa [turnStep, meridianClass] using h

/-- The standard loops have the classes of the three generators. -/
theorem curveClass_standardLoop (i : Fin 3) :
    curveClass o ℂ A (Canon.Skein.TwicePuncturedDisc.standardLoop i).range =
      ![sideClass o A 1, meridianClass o A, sideClass o A 0] i := by
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  · have hC : IsDiscCircle (-2) 1 := by norm_num [IsDiscCircle]
    show curveClass o ℂ A (discLoop hC).range = sideClass o A 1
    rw [range_discLoop]
    have h := curveClass_discCircle_eq o A (fun u => -2 + turnStep u / 4)
      (fun u => 1 + turnStep u / 4) (by unfold turnStep; fun_prop) (by unfold turnStep; fun_prop)
      (fun u => by
        obtain ⟨h0, h1⟩ := turnStep_mem u
        refine ⟨by linarith, ?_, ?_, ?_⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact fun h => by linarith
        · rw [show -2 - (-2 + turnStep u / 4) = -(turnStep u / 4) by ring, abs_neg,
            abs_of_nonneg (by linarith)]
          exact fun h => by linarith)
    norm_num [turnStep, sideClass, levelCentre, circleRadius] at h ⊢
    exact h
  · have hC : IsDiscCircle 2 1 := by norm_num [IsDiscCircle]
    show curveClass o ℂ A (discLoop hC).range = meridianClass o A
    rw [range_discLoop, meridianClass]
  · have hC : IsDiscCircle 0 (7 / 2) := by norm_num [IsDiscCircle]
    show curveClass o ℂ A (discLoop hC).range = sideClass o A 0
    rw [range_discLoop]
    have h := curveClass_discCircle_eq o A (fun u => -(104 / 413) * turnStep u)
      (fun u => 7 / 2 + (1520 / 413 - 7 / 2) * turnStep u) (by unfold turnStep; fun_prop)
      (by unfold turnStep; fun_prop)
      (fun u => by
        obtain ⟨h0, h1⟩ := turnStep_mem u
        refine ⟨by nlinarith, ?_, ?_, ?_⟩
        · rw [abs_of_nonpos (by nlinarith)]; nlinarith
        · rw [abs_of_pos (by nlinarith)]; exact fun h => by nlinarith
        · rw [abs_of_neg (by nlinarith)]; exact fun h => by nlinarith)
    norm_num [turnStep, sideClass, levelCentre, circleRadius] at h ⊢
    exact h

/-- The classes of disjoint circles commute. -/
theorem commute_discCircle {c R c' R' : ℝ} (h : R + R' < |c - c'| ∨ |c - c'| + R' < R) :
    Commute (curveClass o ℂ A (discCircle c R)) (curveClass o ℂ A (discCircle c' R')) := by
  rw [curveClass_of_boundaryless, curveClass_of_boundaryless]
  refine SkeinAlgebra.commute_mk_ofSet_prod o ℂ A _ _ (disjoint_left.2 fun p hp hp' => ?_)
  have hp1 : ‖discPlane p - c‖ = R := hp
  have hp2 : ‖discPlane p - c'‖ = R' := hp'
  have e : ‖((c : ℂ) - c')‖ = |c - c'| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases h with h | h
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (c : ℂ) (discPlane p) (c' : ℂ)
    rw [norm_sub_rev (c : ℂ) (discPlane p), hp1, hp2, e] at h1
    linarith
  · have h1 := norm_sub_le_norm_sub_add_norm_sub (discPlane p) (c' : ℂ) (c : ℂ)
    rw [hp1, hp2, norm_sub_rev (c' : ℂ) (c : ℂ), e] at h1
    linarith

/-- The three generators commute. -/
theorem commute_generators :
    Commute (sideClass o A 0) (sideClass o A 1) ∧ Commute (sideClass o A 0) (meridianClass o A) ∧
      Commute (sideClass o A 1) (meridianClass o A) :=
  ⟨commute_discCircle o A (Or.inr (by norm_num [levelCentre, circleRadius])),
    commute_discCircle o A (Or.inr (by norm_num [levelCentre, circleRadius])),
    commute_discCircle o A (Or.inl (by norm_num [levelCentre, circleRadius]))⟩

/-- The monomial with `i`, `l` and `k` loops. -/
def loopMonomial (k i l : ℕ) : SkeinModule (thickenedOrientation o) ℂ A :=
  meridianClass o A ^ k * (sideClass o A 0 ^ i * sideClass o A 1 ^ l)

/-- The monomials span the skein algebra of the disc. -/
theorem mem_span_loopMonomial (x : SkeinModule (thickenedOrientation o) ℂ A) :
    x ∈ Submodule.span ℂ (range fun p : ℕ × ℕ × ℕ => loopMonomial o A p.1 p.2.1 p.2.2) := by
  set Φ := OtherBridge.skeinAlgebraEquiv ℂ A o (show Module.finrank ℝ (ℝ × ℝ) = 2 by simp)
  set G : Set (SkeinModule (thickenedOrientation o) ℂ A) :=
    range ![sideClass o A 1, meridianClass o A, sideClass o A 0]
  have hx : x ∈ Algebra.adjoin ℂ G := by
    obtain ⟨z, rfl⟩ := Φ.surjective x
    have hu : z ∈ Algebra.adjoin ℂ (range fun γ : Canon.SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) Disc2 =>
        Canon.SkeinAlgebra.mk o.toOther ℂ A γ.flatLift) := by
      rw [Canon.SkeinAlgebra.adjoin_simpleClosedCurve_eq_top _ ℂ A (by simp)]
      trivial
    induction hu using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨γ, rfl⟩ := hy
      by_cases hγ : γ.BoundsDisc
      · obtain ⟨u, hu⟩ :=
          Canon.SimpleClosedCurve.exists_mk_flatLift_of_boundsDisc (by simp) o.toOther ℂ A hγ
        beta_reduce
        rw [hu, map_smul, map_one]
        exact Subalgebra.smul_mem _ (one_mem _) _
      · obtain ⟨i, hi⟩ := Canon.Skein.TwicePuncturedDisc.exists_isIsotopic_standardLoop γ hγ
        beta_reduce
        rw [Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ ℂ A hi.flatLift, skeinAlgebraEquiv_flatLift,
          curveClass_standardLoop]
        exact Algebra.subset_adjoin (mem_range_self i)
    | algebraMap r => rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ r
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
  refine Submodule.span_mono (fun y hy => ?_) hx
  obtain ⟨hba, hbx, hax⟩ := commute_generators o A
  induction hy using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    fin_cases i
    · exact ⟨(0, 0, 1), by simp [loopMonomial]⟩
    · exact ⟨(1, 0, 0), by simp [loopMonomial]⟩
    · exact ⟨(0, 1, 0), by simp [loopMonomial]⟩
  | one => exact ⟨(0, 0, 0), by simp [loopMonomial]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨⟨k, i, l⟩, rfl⟩ := hy
    obtain ⟨⟨k', i', l'⟩, rfl⟩ := hz
    refine ⟨(k + k', i + i', l + l'), ?_⟩
    simp only [loopMonomial, pow_add]
    have h1 : Commute (sideClass o A 0 ^ i * sideClass o A 1 ^ l) (meridianClass o A ^ k') :=
      (hbx.pow_pow i k').mul_left (hax.pow_pow l k')
    have h2 : Commute (sideClass o A 1 ^ l) (sideClass o A 0 ^ i') := (hba.pow_pow i' l).symm
    rw [mul_assoc (meridianClass o A ^ k) (_ * _), ← mul_assoc (_ * _) (meridianClass o A ^ k'),
      h1.eq, mul_assoc (meridianClass o A ^ k'), ← mul_assoc (meridianClass o A ^ k),
      mul_assoc (sideClass o A 0 ^ i) (sideClass o A 1 ^ l),
      ← mul_assoc (sideClass o A 1 ^ l) (sideClass o A 0 ^ i'), h2.eq,
      mul_assoc (sideClass o A 0 ^ i') (sideClass o A 1 ^ l), ← mul_assoc (sideClass o A 0 ^ i)]

/-- The cable of the two vertical bands is a product of powers. -/
theorem mk_cable_levelVerticalBand (i l : ℕ) :
    SkeinModule.mk (thickenedOrientation o) ℂ A (cable slabModel levelVerticalBand ![i, l]) =
      sideClass o A 0 ^ i * sideClass o A 1 ^ l := by
  have hγ := isCurveSystem_levelCurve
  have hb : ∀ a : Fin 2, IsBandFamily slabModel fun _ : Fin 1 => levelVerticalBand a := fun a =>
    (isBandFamily_verticalBand_standard (hγ.1 a) (hγ.2 a) (hγ.3 a) (hγ.4 a) (hγ.5 a)).1
  have hp : ∀ a : Fin 2, ∀ n : ℕ, sideClass o A a ^ n = SkeinModule.mk (thickenedOrientation o) ℂ A
      (cable slabModel (fun _ : Fin 1 => levelVerticalBand a) fun _ => n) := fun a n => by
    rw [sideClass, ← range_levelCurve, levelVerticalBand,
      mk_cable_verticalBand_eq_pow o ℂ A (hγ.1 a) (hγ.2 a) (hγ.3 a) (hγ.4 a) (hγ.5 a)]
  rw [hp, hp]
  refine (SkeinAlgebra.mk_mul_mk_of_disjoint o ℂ A ?_ ?_).symm
  · rw [levelVerticalBand, levelVerticalBand, coe_cable_verticalBand_standard (hb 0),
      coe_cable_verticalBand_standard (hb 1)]
    refine (Disjoint.mono (fst_image_prod_subset _ _) (fst_image_prod_subset _ _)) ?_
    refine disjoint_left.2 ?_
    rintro p ⟨s, rfl⟩ ⟨t, e⟩
    have e' := congrArg (fun p : Disc2 => ‖discRatio (discPlane p)‖) e
    simp only [discRatio_levelCurve, norm_mul, norm_page, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (bookLevel_mem _).1.le] at e'
    norm_num [bookLevel] at e'
  · rw [coe_cable isBandFamily_levelVerticalBand, coe_cable (hb 0), coe_cable (hb 1)]
    ext x
    simp [Fin.exists_fin_two]

variable {o} (ho : (thickenedOrientation o).Preserves
  ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) bookMap)
  {ρ : symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule knot43 ℂ A)}
  (hρ : IsKnotPeripheralAction knot43 A ρ)

include ho hρ in
/-- The monomials go to the powers of the meridian on the side skeins. -/
theorem map_loopMonomial (k i l : ℕ) :
    SkeinModule.map (thickenedOrientation o)
        ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) ℂ A bookMap
        (loopMonomial o A k i l) =
      (ρ (threaded A detForm (1, 0)) ^ k) (torusKnotSkein A i l) := by
  suffices h : ∀ k : ℕ, ∃ L : FramedLink slabModel (Disc2 × ℝ),
      SkeinModule.mk (thickenedOrientation o) ℂ A L = loopMonomial o A k i l ∧
      (∀ p ∈ (L : Set (Disc2 × ℝ)), 1 / ((k : ℝ) + 1) ≤ ‖discPlane p.1 - 2‖) ∧
      SkeinModule.map (thickenedOrientation o)
          ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) ℂ A bookMap
          (SkeinModule.mk (thickenedOrientation o) ℂ A L) =
        (ρ (threaded A detForm (1, 0)) ^ k) (torusKnotSkein A i l) by
    obtain ⟨L, hL, -, h2⟩ := h k
    rw [← hL, h2]
  intro k
  induction k with
  | zero =>
    refine ⟨cable slabModel levelVerticalBand ![i, l], ?_, fun p hp => ?_, ?_⟩
    · rw [mk_cable_levelVerticalBand, loopMonomial, pow_zero, one_mul]
    · obtain ⟨a, s, t, -, rfl⟩ := coe_cable_subset levelVerticalBand ![i, l] hp
      have := one_lt_norm_levelCurve a s
      simp only [Nat.cast_zero, zero_add, div_one]
      exact this.le
    · rw [map_bookMap_cable_levelCurves ho, pow_zero, Module.End.one_apply]
  | succ k ih =>
    obtain ⟨L, hL, hfar, hmap⟩ := ih
    set ε : ℝ := 1 / ((k : ℝ) + 2) with hε_def
    have hε : 0 < ε := by positivity
    have hεk : ε < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hε1 : ε ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    have hC : IsDiscCircle 2 ε := ⟨hε, by rw [abs_of_pos two_pos]; linarith,
      by simpa using hε.ne, by norm_num; linarith⟩
    obtain ⟨C, hCset, hCcl⟩ := exists_framedLink_discCircle hC o A
    have hd : Disjoint (Prod.fst '' (C : Set (Disc2 × ℝ))) (Prod.fst '' (L : Set (Disc2 × ℝ))) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      rw [hCset] at hp
      have h1 : ‖discPlane p.1 - 2‖ = ε := by simpa [discCircle] using hp.1
      rw [← e] at h1
      linarith [hfar q hq]
    have hdisj := LinkClass.disjoint_of_disjoint_fst hd
    have e := SkeinAlgebra.mk_mul_mk_of_disjoint o ℂ A hd (FramedLink.coe_union hdisj)
    refine ⟨C.union L, ?_, fun p hp => ?_, ?_⟩
    · rw [← e, ← hCcl, curveClass_discCircle_two o A hε hε1, hL, loopMonomial, loopMonomial,
        ← mul_assoc, ← pow_succ']
    · rw [FramedLink.coe_union hdisj] at hp
      push_cast
      rw [show (k : ℝ) + 1 + 1 = k + 2 by ring, ← hε_def]
      rcases hp with hp | hp
      · rw [hCset] at hp
        have h1 : ‖discPlane p.1 - 2‖ = ε := by simpa [discCircle] using hp.1
        exact h1.ge
      · exact hεk.le.trans (hfar p hp)
    · rw [← e, ← hCcl, ← meridian_map_bookMap ho A hρ hε hε1 L
        (fun p hp => hεk.trans_le (hfar p hp)), hmap, pow_succ', Module.End.mul_apply]

omit ho in
include hρ in
/-- **The side skeins generate the skein module over the meridian.** -/
theorem span_meridian_torusKnotSkein_eq_top :
    Submodule.span ℂ (range fun p : ℕ × ℕ × ℕ =>
      (ρ (threaded A detForm (1, 0)) ^ p.1) (torusKnotSkein A p.2.1 p.2.2)) = ⊤ := by
  obtain ⟨o, ho⟩ := exists_preserves_bookMap
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, rfl⟩ := surjective_map_bookMap ho A y
  have h := Submodule.mem_map_of_mem (f := SkeinModule.map (thickenedOrientation o)
    ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) ℂ A bookMap)
    (mem_span_loopMonomial o A x)
  rw [Submodule.map_span, ← range_comp] at h
  simpa only [comp_def, map_loopMonomial A ho hρ] using h

end ConjectureProofs.DAHA

end
