import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandSlide
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleWord
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pushing points round all the holes of the standard surface

An annulus of the upper sheet surrounds all the holes. In it `n` points are put over one another
at the top, and a slide along it, by an amount proportional to the height near the middle, brings
the `i`-th of them back after `i + 1` turns. The points are fixed by the twists in the single
handles and are joined to the base point through points fixed by them.

## Main definitions

* `Canon.StandardSurface.slideBand`: the band round all the holes;
* `Canon.StandardSurface.slidePoint`: the points;
* `Canon.StandardSurface.pointSlide`: the slides.

## Main results

* `Canon.StandardSurface.handleWord_eq_self`: the handle twists fix the region of the points;
* `Canon.StandardSurface.fromPath_slideTrack`: the track of the `i`-th point, based at the base
  point, is a power of the loop round all the holes.
-/

noncomputable section

open Set Filter Function
open scoped Topology unitInterval Manifold ContDiff
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The radius at a height of the band. -/
def slideRadius (g : ℕ) (s : ℝ) : ℝ :=
  (innerRadius 0 g + outerRadius 0 g) / 2 + Real.arctan s / (2 * Real.pi)

/-- The radii are those of the annulus. -/
theorem slideRadius_mem (g : ℕ) (s : ℝ) :
    slideRadius g s ∈ Ioo (innerRadius 0 g) (outerRadius 0 g) := by
  have hd : outerRadius 0 g = innerRadius 0 g + 1 / 2 := by
    simp only [outerRadius, innerRadius]; ring
  have h : |Real.arctan s / (2 * Real.pi)| < 1 / 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_lt_iff₀ (by positivity),
      abs_lt]
    constructor <;> linarith [Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s]
  rw [abs_lt] at h
  simp only [slideRadius, mem_Ioo]
  constructor <;> linarith

/-- The plane coordinates of the band round all the holes. -/
def slidePlane (g : ℕ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (centreBetween 0 g - slideRadius g u.2 * Real.cos (2 * Real.pi * u.1),
    -(slideRadius g u.2 * Real.sin (2 * Real.pi * u.1)))

/-- The band round all the holes, in polar coordinates. -/
def slideBand (hg : 0 < g) (u : ℝ × ℝ) : Surface g :=
  polar hg le_rfl (slideRadius g u.2, 2 * Real.pi * u.1)

/-- The plane coordinates of a point of the band. -/
theorem polarPlane_slideRadius (g : ℕ) (u : ℝ × ℝ) :
    polarPlane 0 g (slideRadius g u.2, 2 * Real.pi * u.1) = slidePlane g u := by
  obtain ⟨h0, h1⟩ := slideRadius_mem g u.2
  simp [polarPlane, slidePlane, max_eq_right h0.le, min_eq_right h1.le]

/-- The profile is positive over the band. -/
theorem profile_slidePlane_pos (hg : 0 < g) (u : ℝ × ℝ) :
    0 < profile g !₂[(slidePlane g u).1, (slidePlane g u).2, 0] := by
  rw [← polarPlane_slideRadius]
  exact profile_polarPlane_pos hg le_rfl _

/-- The coordinates of a point of the band. -/
theorem incl_slideBand {hg : 0 < g} (u : ℝ × ℝ) : incl (slideBand hg u) =
    !₂[(slidePlane g u).1, (slidePlane g u).2,
      √(profile g !₂[(slidePlane g u).1, (slidePlane g u).2, 0])] := by
  show incl (lift g true (polarPlane 0 g _)) = _
  rw [incl_lift true (inRegion_polarPlane hg le_rfl _), polarPlane_slideRadius]
  simp [sign]

/-- The band is above the horizontal plane. -/
theorem incl_slideBand_two_pos {hg : 0 < g} (u : ℝ × ℝ) : 0 < incl (slideBand hg u) 2 := by
  rw [incl_slideBand]
  simpa using Real.sqrt_pos.2 (profile_slidePlane_pos hg u)

/-- The plane coordinates are smooth. -/
theorem contDiff_slidePlane (g : ℕ) : ContDiff ℝ ∞ (slidePlane g) := by
  have h : ContDiff ℝ ∞ fun u : ℝ × ℝ => slideRadius g u.2 :=
    contDiff_const.add (((Real.contDiff_arctan (n := ∞)).comp contDiff_snd).div_const _)
  exact (contDiff_const.sub (h.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)))
    ).prodMk (h.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).neg

/-- The differential of the plane coordinates is injective. -/
theorem injective_fderiv_slidePlane (hg : 0 < g) (u : ℝ × ℝ) :
    Injective (fderiv ℝ (slidePlane g) u) := by
  have hpos : 0 < slideRadius g u.2 := (radius_lt hg).1.trans (slideRadius_mem g u.2).1
  have hR : HasFDerivAt (fun u : ℝ × ℝ => slideRadius g u.2)
      ((1 / (1 + u.2 ^ 2) / (2 * Real.pi)) • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    (((Real.hasDerivAt_arctan u.2).div_const (2 * Real.pi)).const_add _).comp_hasFDerivAt u
      hasFDerivAt_snd
  have hl : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) u.1 := by
    simpa using (hasDerivAt_id u.1).const_mul (2 * Real.pi)
  have hc := ((Real.hasDerivAt_cos _).comp u.1 hl).comp_hasFDerivAt u
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hs := ((Real.hasDerivAt_sin _).comp u.1 hl).comp_hasFDerivAt u
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hd : HasFDerivAt (slidePlane g) _ u :=
    ((hR.fun_mul hc).const_sub (centreBetween 0 g)).prodMk (hR.fun_mul hs).fun_neg
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [ContinuousLinearMap.prod_apply, neg_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.mk_eq_zero,
    neg_eq_zero, Function.comp_apply] at hv
  obtain ⟨h1, h2⟩ := hv
  have := Real.pi_pos
  have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * u.1)
  have e1 : (1 / (1 + u.2 ^ 2) / (2 * Real.pi)) * v.2 = 0 := by
    linear_combination Real.cos (2 * Real.pi * u.1) * h1 + Real.sin (2 * Real.pi * u.1) * h2 -
      (1 / (1 + u.2 ^ 2) / (2 * Real.pi)) * v.2 * hsc
  have e2 : slideRadius g u.2 * (2 * Real.pi) * v.1 = 0 := by
    linear_combination Real.cos (2 * Real.pi * u.1) * h2 - Real.sin (2 * Real.pi * u.1) * h1 -
      slideRadius g u.2 * (2 * Real.pi) * v.1 * hsc
  exact Prod.ext ((mul_eq_zero.1 e2).resolve_left (by positivity))
    ((mul_eq_zero.1 e1).resolve_left (by positivity))

/-- Parameters with the same plane coordinates differ by whole turns. -/
theorem eq_of_slidePlane_eq (hg : 0 < g) {p q : ℝ × ℝ} (h : slidePlane g p = slidePlane g q) :
    p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := by
  have hp := (radius_lt hg).1.trans (slideRadius_mem g p.2).1
  have hq := (radius_lt hg).1.trans (slideRadius_mem g q.2).1
  simp only [slidePlane, Prod.mk.injEq, sub_right_inj, neg_inj] at h
  obtain ⟨hc, hs⟩ := h
  have e : slideRadius g p.2 ^ 2 = slideRadius g q.2 ^ 2 := by
    linear_combination (slideRadius g p.2 * Real.cos (2 * Real.pi * p.1) +
        slideRadius g q.2 * Real.cos (2 * Real.pi * q.1)) * hc +
      (slideRadius g p.2 * Real.sin (2 * Real.pi * p.1) +
        slideRadius g q.2 * Real.sin (2 * Real.pi * q.1)) * hs -
      slideRadius g p.2 ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * p.1) +
      slideRadius g q.2 ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * q.1)
  have he := (pow_left_inj₀ hp.le hq.le two_ne_zero).1 e
  have h2 : p.2 = q.2 := by
    simp only [slideRadius, add_right_inj] at he
    exact Real.arctan_injective ((div_left_inj' (by positivity)).1 he)
  refine ⟨h2, ?_⟩
  rw [he] at hc hs
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hq.ne' hc) (mul_left_cancel₀ hq.ne' hs))
  refine ⟨-m, ?_⟩
  have := Real.pi_pos
  push_cast
  nlinarith

/-- The band is a band. -/
theorem isAnnularBand_slideBand (hg : 0 < g) : IsAnnularBand (𝓡 2) (slideBand hg) := by
  let F : ℝ × ℝ → Space := fun u => !₂[(slidePlane g u).1, (slidePlane g u).2,
    √(profile g !₂[(slidePlane g u).1, (slidePlane g u).2, 0])]
  have he : incl ∘ slideBand hg = F := funext incl_slideBand
  have hp := contDiff_slidePlane g
  have hq : ContDiff ℝ ∞ fun u => (!₂[(slidePlane g u).1, (slidePlane g u).2, 0] : Space) :=
    contDiff_piLp' 2 fun k => by
      fin_cases k
      · simpa using hp.fst
      · simpa using hp.snd
      · simpa using contDiff_const
  have hF : ContDiff ℝ ∞ F := contDiff_piLp' 2 fun k => by
    fin_cases k
    · simpa [F] using hp.fst
    · simpa [F] using hp.snd
    · simpa [F] using contDiff_iff_contDiffAt.2 fun u =>
        (((contDiff_profile g).comp hq).contDiffAt (x := u)).sqrt (profile_slidePlane_pos hg u).ne'
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (slideBand hg) :=
    contMDiff_of_incl (he ▸ hF.contMDiff)
  refine ⟨hsm, fun x t => ?_, fun p q h => ?_, fun u => ?_⟩
  · refine isEmbedding_incl.injective ?_
    rw [incl_slideBand, incl_slideBand]
    simp [slidePlane, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · refine eq_of_slidePlane_eq hg ?_
    have h0 := congrArg (fun p => incl p 0) h
    have h1 := congrArg (fun p => incl p 1) h
    simp [incl_slideBand] at h0 h1
    exact Prod.ext h0 h1
  · have h := mfderiv_comp u (contMDiff_incl.mdifferentiable (by simp) _)
      (hsm.mdifferentiable (by simp) u)
    rw [he, mfderiv_eq_fderiv] at h
    let π₂ : Space →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
    have hπ : π₂ ∘ F = slidePlane g := funext fun v => by simp [π₂, F]
    have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (slideBand hg) u) := fun v w hvw => by
      refine injective_fderiv_slidePlane hg u ?_
      rw [← hπ, fderiv_comp u π₂.differentiableAt (hF.differentiable (by simp) u),
        ContinuousLinearMap.fderiv]
      exact congrArg π₂ ((congrArg (fun L => L v) h).trans
        ((congrArg (mfderiv (𝓡 2) (𝓡 3) incl (slideBand hg u)) hvw).trans
          (congrArg (fun L => L w) h).symm))
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (slideBand hg) u
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hi⟩

/-- The amount of the slides: `4 n s` near the middle, zero beyond height one half. -/
def slideAmount (n : ℕ) (s : ℝ) : ℝ :=
  4 * n * s * (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) s

/-- The amount is smooth. -/
theorem contDiff_slideAmount (n : ℕ) : ContDiff ℝ ∞ (slideAmount n) :=
  (contDiff_const.mul contDiff_id).mul (ContDiffBump.contDiff _)

/-- The amount vanishes beyond height one half. -/
theorem slideAmount_of_notMem {n : ℕ} {s : ℝ} (h : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    slideAmount n s = 0 := by
  rw [slideAmount, ContDiffBump.zero_of_le_dist, mul_zero]
  rw [Real.dist_eq, sub_zero]
  by_contra hc
  rw [not_le, abs_lt] at hc
  exact h ⟨hc.1.le, hc.2.le⟩

/-- The height of the `i`-th of `n` points. -/
def slideHeight (n i : ℕ) : ℝ := ((i : ℝ) + 1) / (4 * n)

/-- The amount at the height of a point is the number of its turns. -/
theorem slideAmount_slideHeight {n i : ℕ} (h : i < n) :
    slideAmount n (slideHeight n i) = ((i + 1 : ℕ) : ℤ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le i).trans_lt h
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
  rw [slideAmount, ContDiffBump.one_of_mem_closedBall, slideHeight]
  · push_cast; field_simp
  · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, slideHeight, abs_of_pos (by positivity),
      div_le_iff₀ (by positivity)]
    linarith

/-- The `i`-th of `n` points at the top of the band. -/
def slidePoint (hg : 0 < g) (n i : ℕ) : Surface g := slideBand hg (-(1 / 4), slideHeight n i)

/-- The points are different. -/
theorem slidePoint_injective (hg : 0 < g) {n i j : ℕ} (hn : 0 < n)
    (h : slidePoint hg n i = slidePoint hg n j) : i = j := by
  have h2 := ((isAnnularBand_slideBand hg).injective_mod _ _ h).1
  simp only [slideHeight] at h2
  rw [div_left_inj' (by positivity), add_left_inj] at h2
  exact_mod_cast h2

/-- The region of the points and of the paths to them from the base point: the points of the
front upper quarter on the rim or far from the axis. -/
def slideRegion (g : ℕ) : Set (Surface g) :=
  quarter g (true, true) ∩ {p | 2 ≤ incl p 1 ∨ incl p 2 = 0}

/-- The points are far from the axis. -/
theorem two_le_slidePoint (hg : 2 ≤ g) (n i : ℕ) :
    2 ≤ incl (slidePoint (g := g) (by omega) n i) 1 := by
  have h := (slideRadius_mem g (slideHeight n i)).1
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  rw [slidePoint, incl_slideBand]
  simp [slidePlane, mul_neg, show 2 * Real.pi * (4 : ℝ)⁻¹ = Real.pi / 2 by ring] at h ⊢
  simp only [innerRadius, centreBetween] at h
  push_cast at h
  linarith

/-- The points are in the region. -/
theorem slidePoint_mem (hg : 2 ≤ g) (n i : ℕ) :
    slidePoint (g := g) (by omega) n i ∈ slideRegion g := by
  have h := two_le_slidePoint hg n i
  refine ⟨⟨?_, ?_⟩, Or.inl h⟩
  · simp [sign]; linarith
  · simp only [slidePoint, sign, if_true, one_mul]
    exact (incl_slideBand_two_pos _).le

/-- The twists in the handles fix the region. -/
theorem handleWord_eq_self (k : ℕ → ℤ) (l : ℕ) {p : Surface g} (hp : p ∈ slideRegion g) :
    handleWord g k l p = p := by
  obtain ⟨⟨hy, hz⟩, hp⟩ := hp
  simp only [sign, if_true, one_mul] at hy hz
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [handleWord]
    split_ifs with h
    · simp only [Diffeomorph.coe_trans, handleTwists, Function.comp_apply, ih]
      rw [arcTwist_eq_self h _ (Or.inl (by simp [sign]; linarith))]
      show twistMap g l (l + 1) _ p = p
      refine twistMap_eq_self l.lt_succ_self _ ?_
      rcases hp with hp | hp
      · refine Or.inr (Or.inr ?_)
        have e : outerRadius l (l + 1) = 7 / 4 := by
          simp only [outerRadius, centreBetween]; push_cast; ring
        rw [e, sqDist, plane]
        nlinarith [sq_nonneg (incl p 0 - centreBetween l (l + 1))]
      · exact Or.inl hp.le
    · exact ih

/-- The points are joined to the base point in the region. -/
theorem joinedIn_slidePoint (hg : 2 ≤ g) (n i : ℕ) :
    JoinedIn (slideRegion g) (base g) (slidePoint (g := g) (by omega) n i) := by
  set p := slidePoint (g := g) (by omega) n i
  have h2 : 2 ≤ incl p 1 := two_le_slidePoint hg n i
  have hz : 0 ≤ sign true * incl p 2 := (slidePoint_mem hg n i).1.2
  set a : ℝ := incl p 0
  set b : ℝ := incl p 1
  have hab : a ^ 2 + b ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := by
    simpa [factor, a, b] using factor_incl_nonneg p none
  have hab' : a ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := by nlinarith [sq_nonneg b]
  have hb : b ≤ rim g a := Real.le_sqrt_of_sq_le (by linarith)
  refine ((joinedIn_rim_segment (x₀ := -(3 * (g : ℝ) + 2)) (x₁ := a) ?_ ?_ true true false).mono
    ?_).trans ?_ |> fun h => by rwa [lift_rim_base] at h
  · rw [abs_neg, abs_of_nonneg (by positivity)]
  · exact (sq_le_sq.1 hab').trans_eq (abs_of_nonneg (by positivity))
  · rintro x ⟨⟨⟨hy, hz₁⟩, -, hz₂⟩, -⟩
    refine ⟨⟨hy, hz₁⟩, Or.inr ?_⟩
    simp [sign] at hz₁ hz₂
    linarith
  · let y : I → ℝ := fun t => (1 - (t : ℝ)) * rim g a + t * b
    have hy : ∀ t, b ≤ y t ∧ y t ≤ rim g a := fun t =>
      ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
    have hreg : ∀ t, InRegion g (a, y t) := fun t =>
      inRegion_of_le (w := plane p) (inRegion_plane p)
        (by
          show |b| ≤ |y t|
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [(hy t).1])]
          exact (hy t).1)
        (by rw [abs_of_nonneg (by linarith [(hy t).1])]; exact (hy t).2)
    refine ⟨{ toFun := fun t => lift g true (a, y t)
              continuous_toFun := continuous_lift true (by unfold y; fun_prop) hreg
              source' := by simp [y, sign]
              target' := by simpa [y, a, b, plane] using lift_plane hz }, fun t => ?_⟩
    refine ⟨lift_mem (q := (true, true)) (hreg t) (by simp [sign]; linarith [(hy t).1]),
      Or.inl ?_⟩
    show 2 ≤ incl (lift g true (a, y t)) 1
    rw [incl_lift true (hreg t)]
    simp
    linarith [(hy t).1]

/-- The slide by a multiple of the amount. -/
def slideMap (hg : 0 < g) (n : ℕ) (t : ℝ) : Surface g → Surface g :=
  Band.slide (slideBand hg) fun s => t * slideAmount n s

/-- The slides by the multiples form a smooth family. -/
theorem contMDiff_slideMap (hg : 0 < g) (n : ℕ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × Surface g => slideMap hg n p.1 p.2 :=
  Band.contMDiff_slide_family (isAnnularBand_slideBand hg) (contDiff_slideAmount n)
    fun _ => slideAmount_of_notMem

/-- Slides by opposite multiples are inverse. -/
theorem slideMap_neg (hg : 0 < g) (n : ℕ) (t : ℝ) (x : Surface g) :
    slideMap hg n (-t) (slideMap hg n t x) = x := by
  rw [slideMap, slideMap, Band.slide_slide (isAnnularBand_slideBand hg)]
  simp [Band.slide_zero (isAnnularBand_slideBand hg)]

/-- The slide by no multiple is the identity. -/
theorem slideMap_zero (hg : 0 < g) (n : ℕ) (x : Surface g) : slideMap hg n 0 x = x := by
  simp [slideMap, Band.slide_zero (isAnnularBand_slideBand hg)]

/-- The slides fix the base point. -/
theorem slideMap_base (hg : 0 < g) (n : ℕ) (t : ℝ) : slideMap hg n t (base g) = base g :=
  Band.slide_of_notMem (fun ⟨u, hu⟩ => by
    have := incl_slideBand_two_pos (hg := hg) u
    rw [hu] at this
    simp at this) _

/-- The slide as a diffeomorphism. -/
def pointSlide (hg : 0 < g) (n : ℕ) : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g where
  toFun := slideMap hg n 1
  invFun := slideMap hg n (-1)
  left_inv := slideMap_neg hg n 1
  right_inv x := by simpa using slideMap_neg hg n (-1) x
  contMDiff_toFun := (contMDiff_slideMap hg n).comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := (contMDiff_slideMap hg n).comp (contMDiff_const.prodMk contMDiff_id)

/-- The slide is the slide by the amount itself. -/
theorem pointSlide_apply (hg : 0 < g) (n : ℕ) (x : Surface g) :
    pointSlide hg n x = slideMap hg n 1 x :=
  rfl

/-- The slide brings the points back. -/
theorem pointSlide_slidePoint (hg : 0 < g) {n i : ℕ} (h : i < n) :
    pointSlide hg n (slidePoint hg n i) = slidePoint hg n i := by
  rw [pointSlide_apply, slideMap, slidePoint]
  exact Band.slide_apply_of_int (isAnnularBand_slideBand hg) (m := ((i + 1 : ℕ) : ℤ))
    (by simp [slideAmount_slideHeight h])

/-- The track of a point during the slide. -/
def slideTrack (hg : 0 < g) {n i : ℕ} (h : i < n) :
    Path (slidePoint hg n i) (slidePoint hg n i) where
  toFun t := slideMap hg n t (slidePoint hg n i)
  continuous_toFun := by
    have hc : Continuous fun p : ℝ × Surface g => slideMap hg n p.1 p.2 :=
      (contMDiff_slideMap hg n).continuous
    exact hc.comp₂ (e := fun t : I => (t : ℝ)) (f := fun _ => slidePoint hg n i)
      continuous_subtype_val continuous_const
  source' := (congrArg (fun t : ℝ => slideMap hg n t _) Icc.coe_zero).trans (slideMap_zero hg n _)
  target' := (congrArg (fun t : ℝ => slideMap hg n t _) Icc.coe_one).trans
    ((pointSlide_apply hg n _).symm.trans (pointSlide_slidePoint hg h))

/-- The track of a point, based through the front upper quarter, is a power of the loop round all
the holes. -/
theorem fromPath_slideTrack (hg : 0 < g) {n i : ℕ} (h : i < n)
    (hp : slidePoint hg n i ∈ quarter g (true, true)) :
    FundamentalGroup.fromPath (((ray hp).trans (mk (slideTrack hg h))).trans (ray hp).symm) =
      turnLoop g 0 g true ^ ((i + 1 : ℕ) : ℤ) := by
  set R := slideRadius g (slideHeight n i)
  set N : ℤ := ((i + 1 : ℕ) : ℤ)
  set o : ℝ := outerRadius 0 g
  have hR := slideRadius_mem g (slideHeight n i)
  have hstart : polar hg le_rfl (R, -(Real.pi / 2)) = slidePoint hg n i := by
    show _ = polar hg le_rfl (R, 2 * Real.pi * -(1 / 4))
    congr 1
    (ext <;> simp); ring
  let α : Path (slidePoint hg n i) (outerPoint g 0) :=
    { toFun := fun t => polar hg le_rfl
        ((1 - (t : ℝ)) * R + t * o, (1 - (t : ℝ)) * -(Real.pi / 2))
      continuous_toFun := by fun_prop
      source' := by simpa using hstart
      target' := by simpa using polar_outer hg le_rfl 0 }
  have hα : range α ⊆ quarter g (true, true) := range_subset_iff.2 fun t => by
    have hreg := inRegion_polarPlane (g := g) hg le_rfl
      ((1 - (t : ℝ)) * R + t * o, (1 - (t : ℝ)) * -(Real.pi / 2))
    refine lift_mem (q := (true, true)) hreg ?_
    have hs : Real.sin ((1 - (t : ℝ)) * -(Real.pi / 2)) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [t.2.2, Real.pi_pos])
        (by nlinarith [t.2.1, Real.pi_pos])
    have hm : 0 ≤ max (innerRadius 0 g) (min o ((1 - (t : ℝ)) * R + t * o)) :=
      (radius_lt hg).1.le.trans (le_max_left _ _)
    simp [polarPlane, sign, -mul_neg]
    exact mul_nonpos_of_nonneg_of_nonpos hm hs
  have htrack : mk (slideTrack hg h) =
      ((mk α).trans (mk (circlePath hg le_rfl N))).trans (mk α).symm := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    refine homotopic_of_polar hg le_rfl _ _
      (planeSegment (R, -(Real.pi / 2)) (R, -(Real.pi / 2) + N * (2 * Real.pi)))
      (((planeSegment (R, -(Real.pi / 2)) (o, 0)).trans
        (planeSegment (o, 0) (o, N * (2 * Real.pi)))).trans
        (planeSegment (o, N * (2 * Real.pi)) (R, -(Real.pi / 2) + N * (2 * Real.pi))))
      (fun t => ?_) fun t => ?_
    · show _ = slideMap hg n t (slideBand hg _)
      rw [slideMap, Band.slide_apply (isAnnularBand_slideBand hg)]
      simp only [planeSegment, slideBand, Path.coe_mk_mk]
      rw [slideAmount_slideHeight h]
      congr 1
      ext <;> simp [R, N] <;> ring
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs with ht
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs with ht'
        · simp only [planeSegment, α, Path.coe_mk_mk]
          congr 1
          ext <;> simp
        · simp only [planeSegment, circlePath, Path.coe_mk_mk]
          congr 1
          (ext <;> simp [o]); ring
      · simp only [planeSegment, α, Path.symm_apply, Path.coe_mk_mk, Function.comp_apply,
          unitInterval.coe_symm_eq]
        set t' : ℝ := 2 * (t : ℝ) - 1
        rw [show ((1 - t') • ((o, N * (2 * Real.pi)) : ℝ × ℝ) +
            t' • ((R, -(Real.pi / 2) + N * (2 * Real.pi)) : ℝ × ℝ)) =
            ((1 - (1 - t')) * R + (1 - t') * o,
              (1 - (1 - t')) * -(Real.pi / 2) + N * (2 * Real.pi)) by
          ext <;> simp <;> ring]
        exact polar_periodic hg le_rfl _ _ N
  have hray : (ray hp).trans (mk α) = ray (outerPoint_mem hg le_rfl true) :=
    ray_trans_mk hp _ hα
  rw [htrack, ← ray_circlePath hg le_rfl true N, ← hray]
  simp only [symm_trans, Path.Homotopic.Quotient.trans_assoc]

end Canon.StandardSurface

end
