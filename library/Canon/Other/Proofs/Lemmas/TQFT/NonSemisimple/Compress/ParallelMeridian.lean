import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Topology.DiscCirclesSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SegmentMeridian
import Canon.Other.Proofs.Manifold.Surface.AnnularBand

/-!
# Two parallels with one point between them

If a band meets a set in one point only, at height one half, then the parallels of heights one and
zero differ, in the homology of the complement of the set, by a meridian of the point.

## Main results

* `Canon.IsAnnularBand.exists_meridian_between`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon

open SegmentMeridian

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {S : ClosedOrientedManifold 2} {e : ℝ × ℝ → S.carrier}

/-- A band in the polar coordinates of the plane. -/
private def polarBand (e : ℝ × ℝ → S.carrier) (z : ℂ) : S.carrier := e (z.arg / (2 * π), ‖z‖)

/-- Any angle of a number may stand for its argument. -/
private lemma polarBand_eq (he : IsAnnularBand (𝓡 2) e) {z : ℂ} (hz : z ≠ 0) {θ : ℝ}
    (hθ : (Circle.exp θ : ℂ) = z / ‖z‖) : polarBand e z = e (θ / (2 * π), ‖z‖) := by
  have h : Circle.exp θ = Circle.exp z.arg := Subtype.ext (by
    rw [hθ, Circle.coe_exp, eq_comm, eq_div_iff (by simpa using hz), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rw [polarBand, hm, add_div, mul_div_assoc, div_self Real.two_pi_pos.ne', mul_one,
    he.apply_add_int]

private lemma continuousAt_polarBand (he : IsAnnularBand (𝓡 2) e) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (polarBand e) z := by
  rcases em (z ∈ Complex.slitPlane) with h | h
  · exact he.contMDiff.continuous.continuousAt.comp
      (((Complex.continuousAt_arg h).div_const _).prodMk continuous_norm.continuousAt)
  · have hz' : -z ∈ Complex.slitPlane :=
      (Complex.mem_slitPlane_or_neg_mem_slitPlane hz).resolve_left h
    have hc : ContinuousAt (fun w : ℂ => e (((-w).arg + π) / (2 * π), ‖w‖)) z :=
      he.contMDiff.continuous.continuousAt.comp
        ((((Complex.continuousAt_arg hz').comp continuous_neg.continuousAt).add
          continuousAt_const).div_const _ |>.prodMk continuous_norm.continuousAt)
    refine hc.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    refine (polarBand_eq he hw ?_).symm
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      eq_div_iff (by simpa using hw)]
    calc Complex.exp ((-w).arg * Complex.I) * -1 * ‖w‖
        = -((‖-w‖ : ℂ) * Complex.exp ((-w).arg * Complex.I)) := by rw [norm_neg]; ring
      _ = w := by rw [Complex.norm_mul_exp_arg_mul_I, neg_neg]

private lemma polarBand_circle (he : IsAnnularBand (𝓡 2) e) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    polarBand e ⟨ρ * Real.cos (2 * π * t), ρ * Real.sin (2 * π * t)⟩ = e (t, ρ) := by
  have hz : (⟨ρ * Real.cos (2 * π * t), ρ * Real.sin (2 * π * t)⟩ : ℂ) =
      ρ * (Circle.exp (2 * π * t) : ℂ) := by
    apply Complex.ext <;> simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im]
  have hn : ‖(ρ : ℂ) * (Circle.exp (2 * π * t) : ℂ)‖ = ρ := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  rw [hz, polarBand_eq he (θ := 2 * π * t) (fun h => by rw [h, norm_zero] at hn; linarith)
    (by rw [hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]), hn,
    mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- The segment from the argument and the norm near `1 / 2` to the turned circle misses the
centre. -/
private lemma segment_ne {c u θ x : ℝ} {z : ℂ} (hc : 0 < c) (hc' : c ≤ 1 / 4)
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hz : z = ⟨1 / 2 + 1 / 8 * Real.cos θ, 1 / 8 * Real.sin θ⟩)
    (h₁ : (1 - u) * (z.arg / (2 * π)) + u * (c * Real.sin θ) = x)
    (h₂ : (1 - u) * ‖z‖ + u * (1 / 2 + c * Real.cos θ) = 1 / 2) (m : ℤ) : x ≠ m := by
  rintro rfl
  have hu' : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hcos := abs_le.1 (Real.abs_cos_le_one θ)
  have hsin := abs_le.1 (Real.abs_sin_le_one θ)
  have hre : 0 < z.re := by rw [hz]; show 0 < 1 / 2 + 1 / 8 * Real.cos θ; linarith
  have him : z.im = 1 / 8 * Real.sin θ := by rw [hz]
  have hA : |z.arg / (2 * π)| < 1 / 4 := by
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    linarith
  rw [abs_lt] at hA
  have hm : m = 0 := by
    have e1 : |(m : ℝ)| < 1 := by
      have hcs : |c * Real.sin θ| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos hc]
        exact (mul_le_of_le_one_right hc.le (Real.abs_sin_le_one θ)).trans hc'
      rw [abs_le] at hcs
      rw [← h₁, abs_lt]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hA.1.le hu',
        mul_le_mul_of_nonneg_left hA.2.le hu', mul_le_mul_of_nonneg_left hcs.1 hu.1,
        mul_le_mul_of_nonneg_left hcs.2 hu.1, hu.1, hu.2]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast e1)
  subst hm
  push_cast at h₁
  rcases lt_trichotomy (Real.sin θ) 0 with hs | hs | hs
  · have ha : z.arg < 0 := Complex.arg_neg_iff.2 (by rw [him]; linarith)
    have : z.arg / (2 * π) < 0 := div_neg_of_neg_of_pos ha Real.two_pi_pos
    rcases hu.1.lt_or_eq with h | h
    · nlinarith [mul_neg_of_pos_of_neg (mul_pos h hc) hs]
    · subst h; simp at h₁; linarith
  · have hnorm : ‖z‖ = 1 / 2 + 1 / 8 * Real.cos θ := by
      rw [hz, hs, Complex.norm_def, Complex.normSq_mk, mul_zero, mul_zero, add_zero,
        Real.sqrt_mul_self (by linarith)]
    have hsq : Real.cos θ ^ 2 = 1 := by simpa [hs] using Real.sin_sq_add_cos_sq θ
    have hne : Real.cos θ ≠ 0 := fun h => by simp [h] at hsq
    rw [hnorm] at h₂
    have : ((1 - u) * (1 / 8) + u * c) * Real.cos θ = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · rcases hu.1.lt_or_eq with h' | h'
      · nlinarith [mul_pos h' hc]
      · subst h'; linarith
    · exact hne h
  · have ha : 0 < z.arg := by
      refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by rw [him]; linarith)) fun h => ?_
      have := (Complex.arg_eq_zero_iff.1 h.symm).2
      rw [him] at this
      linarith
    have : 0 < z.arg / (2 * π) := div_pos ha Real.two_pi_pos
    rcases hu.1.lt_or_eq with h | h
    · nlinarith [mul_pos (mul_pos h hc) hs]
    · subst h; simp at h₁; linarith

/-- The parallels on the two sides of the one point of a set in a band differ by a meridian of
that point, in one of the two directions. -/
theorem IsAnnularBand.exists_meridian_between (he : IsAnnularBand (𝓡 2) e) {P : Set S.carrier}
    (hP : ∀ q, e q ∈ P ↔ q.2 = 1 / 2 ∧ ∃ m : ℤ, q.1 = m) (a b : C(Circle, ↥Pᶜ))
    (ha : ∀ t : ℝ, (a (Circle.exp (2 * π * t)) : S.carrier) = e (t, 1))
    (hb : ∀ t : ℝ, (b (Circle.exp (2 * π * t)) : S.carrier) = e (t, 0)) :
    ∃ μ : C(Circle, ↥Pᶜ), IsPointMeridian S P (e (0, 1 / 2)) μ ∧
      (loopHomologyClass a - loopHomologyClass b = loopHomologyClass μ ∨
        loopHomologyClass a - loopHomologyClass b = -loopHomologyClass μ) := by
  set f := polarBand e
  have hd : ∀ w : ℂ, (∀ i : Fin 2, w ≠ ((![0, 1 / 2] : Fin 2 → ℝ) i : ℂ)) →
      w ≠ 0 ∧ f w ∈ Pᶜ := fun w hw => by
    have hw0 : w ≠ 0 := by simpa using hw 0
    refine ⟨hw0, fun h => hw 1 ?_⟩
    obtain ⟨hn, m, hm⟩ := (hP _).1 h
    have hexp : Complex.exp (w.arg * Complex.I) = 1 := by
      rw [← Circle.coe_exp, show w.arg = 2 * π * m by
        rw [← hm]; field_simp, show Circle.exp (2 * π * m) = 1 by
        rw [Circle.exp_eq_one]; exact ⟨m, by ring⟩]
      rfl
    have h2 := Complex.norm_mul_exp_arg_mul_I w
    rw [hexp, mul_one] at h2
    rw [← h2, show ‖w‖ = 1 / 2 from hn]
    simp
  have hcirc : ∀ (x η : ℝ) (t : ℝ), ‖(⟨x + η * Real.cos (2 * π * t),
      η * Real.sin (2 * π * t)⟩ : ℂ) - x‖ = |η| := fun x η t => by
    rw [show (⟨x + η * Real.cos (2 * π * t), η * Real.sin (2 * π * t)⟩ : ℂ) - x =
      η * (Circle.exp (2 * π * t) : ℂ) by
        apply Complex.ext <;> simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im],
      norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hoff : ∀ (j : Fin 2) (t : ℝ), f ⟨(![0, 1 / 2] : Fin 2 → ℝ) j + 1 / 8 * Real.cos (2 * π * t),
      1 / 8 * Real.sin (2 * π * t)⟩ ∈ Pᶜ := fun j t => (hd _ fun i hi => by
    have h := hcirc ((![0, 1 / 2] : Fin 2 → ℝ) j) (1 / 8) t
    rw [hi, ← Complex.ofReal_sub, Complex.norm_real] at h
    fin_cases i <;> fin_cases j <;> norm_num at h).2
  have hne : ∀ (j : Fin 2) (t : ℝ), (⟨(![0, 1 / 2] : Fin 2 → ℝ) j + 1 / 8 * Real.cos (2 * π * t),
      1 / 8 * Real.sin (2 * π * t)⟩ : ℂ) ≠ 0 := fun j t hi => by
    have h := hcirc ((![0, 1 / 2] : Fin 2 → ℝ) j) (1 / 8) t
    rw [hi, zero_sub, norm_neg, Complex.norm_real] at h
    fin_cases j <;> norm_num at h
  have hex : ∀ j : Fin 2, ∃ c : C(Circle, ↥Pᶜ), ∀ t : ℝ, (c (Circle.exp (2 * π * t)) : S.carrier) =
      f ⟨(![0, 1 / 2] : Fin 2 → ℝ) j + 1 / 8 * Real.cos (2 * π * t),
        1 / 8 * Real.sin (2 * π * t)⟩ := fun j =>
    exists_circleLoop (continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (g := f) (f := fun t : ℝ => (⟨(![0, 1 / 2] : Fin 2 → ℝ) j +
          1 / 8 * Real.cos (2 * π * t), 1 / 8 * Real.sin (2 * π * t)⟩ : ℂ)) (x := t)
        (continuousAt_polarBand he (hne j t))
        (Complex.equivRealProdCLM.symm.continuous.comp
          (Continuous.prodMk (f := fun t : ℝ => (![0, 1 / 2] : Fin 2 → ℝ) j +
            1 / 8 * Real.cos (2 * π * t)) (g := fun t : ℝ => 1 / 8 * Real.sin (2 * π * t))
            (by fun_prop) (by fun_prop))).continuousAt)
      (fun t => by simp [mul_add]) (hoff j)
  choose c hc using hex
  have hsum := loopHomologyClass_unitCircle_eq_sum ![0, 1 / 2] (show (1 : ℝ) ^ 2 = 1 by norm_num)
    (show (0 : ℝ) < 1 / 8 by norm_num) (fun i => by fin_cases i <;> norm_num)
    (fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num)
    (f := f) (fun w hw => (continuousAt_polarBand he (hd w hw.2).1).continuousWithinAt)
    (S := Pᶜ) (fun w _ hw => (hd w hw).2) a (fun t => by
      rw [ha, ← polarBand_circle he one_pos t]
      simp [f]) c (fun j t => by rw [hc]; simp)
  rw [Fin.sum_univ_two] at hsum
  -- the circle about the centre is the core
  have hb' : loopHomologyClass (c 0) = loopHomologyClass b := by
    refine loopHomologyClass_eq_of_periodic (S := Pᶜ)
      (H := fun u t => e (t, (1 - u) * (1 / 8)))
      (he.contMDiff.continuous.comp (by fun_prop)) (fun u t => he.periodic t _)
      (fun u hu t h => ?_) (fun t => ?_) fun t => by simp [hb]
    · have := ((hP _).1 h).1
      simp only at this
      nlinarith [hu.1, hu.2]
    · rw [hc, ← polarBand_circle he (show (0 : ℝ) < (1 - 0) * (1 / 8) by norm_num) t]
      simp [f]
  -- the circle about one half is the turned circle of a plane
  let G : E2 → ℝ × ℝ := fun v => ((squeeze (1 / 4) v) 1, 1 / 2 + (squeeze (1 / 4) v) 0)
  let φ : E2 → S.carrier := e ∘ G
  let sw : E2 ≃L[ℝ] ℝ × ℝ :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)
  let tr : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
    { toEquiv := Equiv.addLeft ((0 : ℝ), (1 / 2 : ℝ))
      contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
  have hG : G = fun v => tr (sw (squeeze (1 / 4) v)) := funext fun v => by
    show _ = ((0 : ℝ), (1 / 2 : ℝ)) + _
    simp [G, sw]
  have hGd : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ G := fun v => by
    rw [hG]
    exact ((isLocalDiffeomorph_squeeze (by norm_num) v).comp _ _
      (sw.toDiffeomorph.isLocalDiffeomorph _)).comp (K := 𝓘(ℝ, ℝ × ℝ)) (P := ℝ × ℝ)
      (tr.isLocalDiffeomorph _)
  have hφd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ := fun v =>
    (hGd v).comp (K := 𝓡 2) (P := S.carrier) (he.isLocalDiffeomorph _)
  have hsq : ∀ (v : E2) (i : Fin 2), |(squeeze (1 / 4) v) i| < 1 / 4 := fun v i =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (squeeze (1 / 4) v) i).trans_lt
      (mem_ball_zero_iff.1 (squeeze_mem_ball (by norm_num) v))
  have hφi : Injective φ := fun v w h => by
    obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ h
    simp only [G] at h1 h2
    have hm : m = 0 := by
      have e1 : |(m : ℝ)| < 1 := by
        rw [show (m : ℝ) = (squeeze (1 / 4) w) 1 - (squeeze (1 / 4) v) 1 by linarith, abs_lt]
        constructor <;> linarith [abs_lt.1 (hsq w 1), abs_lt.1 (hsq v 1)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast e1)
    subst hm
    refine injective_squeeze (by norm_num : (1 / 4 : ℝ) ≠ 0) (PiLp.ext fun i => ?_)
    fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; push_cast at h1; linarith
  have hφP : ∀ v, φ v ∈ P ↔ v = 0 := fun v => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨h2, m, h1⟩ := (hP _).1 h
      simp only [G] at h1 h2
      have hm : m = 0 := by
        have e1 : |(m : ℝ)| < 1 := by
          rw [← h1]
          linarith [hsq v 1]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast e1)
      refine (squeeze_eq_zero_iff (by norm_num : (1 / 4 : ℝ) ≠ 0)).1 (PiLp.ext fun i => ?_)
      fin_cases i
      · simp only [Fin.zero_eta, PiLp.zero_apply]; linarith
      · simp only [Fin.mk_one, PiLp.zero_apply]; rw [h1, hm]; simp
    · exact (hP _).2 ⟨by simp [G, h, squeeze_apply], 0, by simp [G, h, squeeze_apply]⟩
  have hφ0 : φ 0 = e (0, 1 / 2) := by simp [φ, G, squeeze_apply]
  let μ : C(Circle, ↥Pᶜ) := ⟨fun w => ⟨φ (circleVector w),
      fun h => circleVector_ne_zero w ((hφP _).1 h)⟩,
    (hφd.contMDiff.continuous.comp continuous_circleVector).subtype_mk _⟩
  set k : ℝ := 1 / 4 * (√2)⁻¹
  have hk : 0 < k := by positivity
  have hk' : k ≤ 1 / 4 := mul_le_of_le_one_right (by norm_num)
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two))
  have hμ : ∀ t : ℝ, (μ (Circle.exp (2 * π * t)) : S.carrier) =
      e (k * Real.sin (2 * π * t), 1 / 2 + k * Real.cos (2 * π * t)) := fun t => by
    show e (G _) = _
    simp only [G, squeeze_apply, norm_circleVector]
    norm_num [circleVector, Circle.coe_exp, Complex.exp_re, Complex.exp_im, k]
  have hμ' : loopHomologyClass (c 1) = loopHomologyClass μ := by
    let z : ℝ → ℂ := fun t => ⟨1 / 2 + 1 / 8 * Real.cos (2 * π * t), 1 / 8 * Real.sin (2 * π * t)⟩
    have hz : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (f := fun t : ℝ => 1 / 2 + 1 / 8 * Real.cos (2 * π * t))
        (g := fun t : ℝ => 1 / 8 * Real.sin (2 * π * t)) (by fun_prop) (by fun_prop))
    have hslit : ∀ t, z t ∈ Complex.slitPlane := fun t => Complex.mem_slitPlane_iff.2
      (Or.inl (by
        show 0 < 1 / 2 + 1 / 8 * Real.cos (2 * π * t)
        linarith [(abs_le.1 (Real.abs_cos_le_one (2 * π * t))).1]))
    refine loopHomologyClass_eq_of_periodic (S := Pᶜ) (H := fun u t => e
      ((1 - u) * ((z t).arg / (2 * π)) + u * (k * Real.sin (2 * π * t)),
        (1 - u) * ‖z t‖ + u * (1 / 2 + k * Real.cos (2 * π * t))))
      (he.contMDiff.continuous.comp ?_) (fun u t => by simp [z, mul_add]) (fun u hu t h => ?_)
      (fun t => ?_) fun t => by simp [hμ]
    · exact (((continuous_const.sub continuous_fst).mul
        (((continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (hslit t)).comp
          hz.continuousAt).comp continuous_snd).div_const _)).add (by fun_prop)).prodMk
        (((continuous_const.sub continuous_fst).mul ((hz.comp continuous_snd).norm)).add
          (by fun_prop))
    · obtain ⟨h2, m, h1⟩ := (hP _).1 h
      exact segment_ne hk hk' hu rfl rfl h2 m h1
    · rw [hc]
      simp [f, z, polarBand]
  rw [hb', hμ'] at hsum
  have hab : loopHomologyClass a - loopHomologyClass b = loopHomologyClass μ := by
    rw [hsum]; abel
  -- the plane or its mirror is positive
  have hbd : ∀ v, Bijective (differential (𝓡 2) (𝓡 2) φ v) := fun v =>
    bijective_differential (hφd v) (by simp)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 2) (o' := S.orientation)
    (hbd 0) with h | h
  · exact ⟨μ, ⟨φ, hφd, hφi, fun v => h.of_isPreconnected isPreconnected_univ
      (fun y _ => (hφd y).contMDiffAt.of_le (by simp)) (fun y _ => hbd y) (mem_univ 0)
      (mem_univ v), hφP, hφ0, fun w => rfl⟩, .inl hab⟩
  · refine ⟨μ.comp ⟨fun w => w⁻¹, continuous_inv⟩, ⟨φ ∘ mirror, fun v =>
      (mirror.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓡 2) (P := S.carrier) (hφd _),
      hφi.comp mirror.injective, fun v => ?_, fun v => (hφP _).trans ?_,
      (congrArg φ (map_zero mirror)).trans hφ0,
      fun w => congrArg φ (mirror_circleVector w).symm⟩,
      .inr ?_⟩
    · have hm : PreservesOrientationAt (standardOrientation 2) (-standardOrientation 2)
          (mirror : E2 → E2) v := by
        show PreservesOrientation (mfderiv (𝓡 2) (𝓡 2) (mirror : E2 → E2) v).toLinearMap
          (euclideanOrientation 2) (-euclideanOrientation 2)
        rw [mfderiv_eq_fderiv, mirror.fderiv]
        exact preservesOrientation_mirror
      exact PreservesOrientationAt.comp (o' := -standardOrientation 2)
        ((preservesOrientationAt_neg_left_iff).2 (h.of_isPreconnected isPreconnected_univ
          (fun y _ => (hφd y).contMDiffAt.of_le (by simp)) (fun y _ => hbd y) (mem_univ 0)
          (mem_univ _)))
        hm ((hφd _).mdifferentiableAt (by simp))
        ((mirror.toDiffeomorph.isLocalDiffeomorph v).mdifferentiableAt (by simp))
    · exact mirror.map_eq_zero_iff
    · rw [loopHomologyClass_inv, neg_neg, hab]

end Canon

end
