/-
Changes of placement as sliding motions.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.RowMove

/-!
# Changes of placement

Two rows with the same entries at the places of two placements are joined by straight slides,
which are the trace of a motion along the real axis.  So the identity morphism between the two
placed spheres follows a morphism into the first row by the rebracketing.

## Main definitions

* `BordismPresentation.ModularFunctor.IsPlacedRow`: a row has its points at the places of a
  placement.
* `BordismPresentation.ModularFunctor.PlaneMotion.ofBijective`.

## Main results

* `BordismPresentation.ModularFunctor.Placement.represents_slideMotion`.
* `BordismPresentation.ModularFunctor.map_cylinderMor_slide`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function BordismB BordismB.ParametrizedSurface RibbonGraphB CategoryTheory
  MonoidalCategory
open DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

namespace PlaneMotion

/-- A smooth family of bijections of the plane with injective derivatives, at rest at both ends
and fixing the far points, is a motion. -/
def ofBijective (F : ℝ → ℂ → ℂ) (hF : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2)
    (hb : ∀ t, Bijective (F t)) (hd : ∀ t w, Function.Injective (fderiv ℝ (F t) w))
    (h0 : ∀ t ≤ (1 / 12 : ℝ), ∀ w, F t w = w) (h1 : ∀ t, (11 / 12 : ℝ) ≤ t → F t = F 1)
    (hfar : ∃ R, ∀ t w, R ≤ ‖w‖ → F t w = w) : PlaneMotion where
  toFun := F
  invFun t := (Equiv.ofBijective _ (hb t)).symm
  left_inv t w := (Equiv.ofBijective _ (hb t)).symm_apply_apply w
  right_inv t w := (Equiv.ofBijective _ (hb t)).apply_symm_apply w
  contDiff_toFun := hF
  contDiff_invFun := by
    let Ψ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, F p.1 p.2)
    have hΨ : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk hF
    have hΨb : Bijective Ψ := by
      refine ⟨fun p q h => ?_, fun q => ⟨(q.1, (Equiv.ofBijective _ (hb q.1)).symm q.2), ?_⟩⟩
      · obtain ⟨t, w⟩ := p
        obtain ⟨t', w'⟩ := q
        simp only [Ψ, Prod.mk.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact Prod.ext rfl ((hb t).1 h)
      · exact Prod.ext rfl ((Equiv.ofBijective _ (hb q.1)).apply_symm_apply q.2)
    have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ Ψ := fun p => by
      refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun y => hΨ.contMDiff y) ?_
      rw [mfderiv_eq_fderiv]
      have hinj : Function.Injective (fderiv ℝ Ψ p) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have hd' : HasFDerivAt (fun q : ℝ × ℂ => F q.1 q.2)
            (fderiv ℝ (fun q : ℝ × ℂ => F q.1 q.2) p) p :=
          (hF.differentiable (by simp) p).hasFDerivAt
        have hΨd : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
            (fderiv ℝ (fun q : ℝ × ℂ => F q.1 q.2) p)) p := hasFDerivAt_fst.prodMk hd'
        rw [hΨd.fderiv] at hv
        obtain ⟨hv1, hv2⟩ : v.1 = 0 ∧ fderiv ℝ (fun q : ℝ × ℂ => F q.1 q.2) p v = 0 :=
          Prod.mk.inj hv
        have hv' : v = (0, v.2) := Prod.ext hv1 rfl
        have hpart : HasFDerivAt (F p.1) ((fderiv ℝ (fun q : ℝ × ℂ => F q.1 q.2) p).comp
            (ContinuousLinearMap.inr ℝ ℝ ℂ)) p.2 :=
          (show HasFDerivAt (fun q : ℝ × ℂ => F q.1 q.2) _ (p.1, p.2) from hd').comp p.2
            (hasFDerivAt_prodMk_right p.1 p.2)
        have h2 : fderiv ℝ (F p.1) p.2 v.2 = 0 := by
          rw [hpart.fderiv]
          show fderiv ℝ (fun q : ℝ × ℂ => F q.1 q.2) p (0, v.2) = 0
          rw [← hv', hv2]
        rw [hv', hd p.1 p.2 (h2.trans (map_zero _).symm)]
        rfl
      exact ⟨hinj, LinearMap.surjective_of_injective
        (f := (fderiv ℝ Ψ p).toLinearMap) hinj⟩
    have e : ∀ q : ℝ × ℂ, (hloc.diffeomorphOfBijective hΨb).symm q =
        (q.1, (Equiv.ofBijective _ (hb q.1)).symm q.2) := fun q => by
      refine (hloc.diffeomorphOfBijective hΨb).injective ?_
      refine ((hloc.diffeomorphOfBijective hΨb).apply_symm_apply q).trans ?_
      exact Prod.ext rfl ((Equiv.ofBijective _ (hb q.1)).apply_symm_apply q.2).symm
    have hsm := (hloc.diffeomorphOfBijective hΨb).symm.contMDiff.contDiff.snd
    rw [show (fun q : ℝ × ℂ => (Equiv.ofBijective _ (hb q.1)).symm q.2) =
      fun q => ((hloc.diffeomorphOfBijective hΨb).symm q).2 from funext fun q => by rw [e q]]
    exact hsm
  of_le := h0
  of_ge := h1
  exists_fixed := hfar

end PlaneMotion

/-- The cutoff of a slide: `1` near the real axis, `0` away from it. -/
def slideCutoff (y : ℝ) : ℝ :=
  1 - smoothStep 1 2 (y ^ 2)

theorem slideCutoff_mem (y : ℝ) : slideCutoff y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothStep_le_one ..), sub_le_self _ (smoothStep_nonneg ..)⟩

theorem contDiff_slideCutoff : ContDiff ℝ ∞ slideCutoff :=
  contDiff_const.sub ((contDiff_smoothStep _ _).comp (contDiff_id.pow 2))

theorem slideCutoff_of_abs_le {y : ℝ} (h : |y| ≤ 1) : slideCutoff y = 1 := by
  rw [slideCutoff, smoothStep_of_le (by norm_num) (by rw [← sq_abs]; nlinarith [abs_nonneg y]),
    sub_zero]

theorem slideCutoff_of_abs_ge {y : ℝ} (h : 2 ≤ |y|) : slideCutoff y = 0 := by
  rw [slideCutoff, smoothStep_of_ge (by norm_num) (by rw [← sq_abs]; nlinarith [abs_nonneg y]),
    sub_self]

namespace Placement

variable {n : ℕ} (π π' : Placement n)

/-- The change of coordinates from one placement to another along the real axis. -/
def change (x : ℝ) : ℝ :=
  π'.profile (π.profileHomeo.symm x)

theorem contDiff_change : ContDiff ℝ ∞ (π.change π') := by
  have hd : ∀ x, HasDerivAt π.profileHomeo (deriv π.profile x) x := fun x =>
    (π.contDiff_profile.differentiable (by simp) x).hasDerivAt
  exact π'.contDiff_profile.comp (π.profileHomeo.contDiff_symm_deriv
    (fun x => (π.deriv_profile_pos x).ne') hd π.contDiff_profile)

theorem change_profile (x : ℝ) : π.change π' (π.profile x) = π'.profile x := by
  rw [change, ← π.profileHomeo_apply, Homeomorph.symm_apply_apply]

theorem strictMono_change : StrictMono (π.change π') := fun x y h => by
  refine π'.strictMono_profile ?_
  by_contra hc
  have := π.strictMono_profile.monotone (not_lt.1 hc)
  rw [← π.profileHomeo_apply, ← π.profileHomeo_apply, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply] at this
  linarith

theorem change_pos {i : ℕ} (hi : i < n) : π.change π' (π.pos i) = π'.pos i := by
  have h0 : |(2 * (i : ℝ)) - 2 * i| ≤ 3 / 5 := by norm_num
  have e := π.profile_eq_line_of_abs hi h0
  have e' := π'.profile_eq_line_of_abs hi h0
  rw [sub_self, mul_zero, add_zero] at e e'
  rw [← e, change_profile, e']

theorem change_of_abs_ge {x : ℝ} (h : 2 * (n : ℝ) + 3 ≤ |x|) : π.change π' x = x := by
  have key : π.profile x = x ∧ π'.profile x = x := by
    rcases le_abs.1 h with h | h
    · exact ⟨π.profile_of_ge (by linarith), π'.profile_of_ge (by linarith)⟩
    · have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact ⟨π.profile_of_le (by linarith), π'.profile_of_le (by linarith)⟩
  conv_lhs => rw [← key.1]
  rw [change_profile, key.2]

theorem exists_abs_change_sub_le : ∃ R, ∀ x, |π.change π' x - x| ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := -(2 * (n : ℝ) + 3)) (b := 2 * (n : ℝ) + 3)
    ).exists_bound_of_continuousOn
      ((π.contDiff_change π').continuous.sub continuous_id).continuousOn
  refine ⟨max R 0, fun x => ?_⟩
  by_cases h : 2 * (n : ℝ) + 3 ≤ |x|
  · rw [π.change_of_abs_ge π' h, sub_self, abs_zero]
    exact le_max_right _ _
  · exact (hR x (abs_le.1 (not_le.1 h).le)).trans (le_max_left _ _)

/-- The family of the slides: the share `c` of the change at the height `y`. -/
def slideMap (c : ℝ) (w : ℂ) : ℂ :=
  ⟨w.re + c * (π.change π' w.re - w.re), w.im⟩

theorem bijective_slideMap {c : ℝ → ℝ} (hc : ∀ y, c y ∈ Icc (0 : ℝ) 1) :
    Bijective fun w : ℂ => π.slideMap π' (c w.im) w := by
  have hmono : ∀ a ∈ Icc (0 : ℝ) 1, StrictMono fun x => x + a * (π.change π' x - x) := by
    intro a ha x y h
    have := π.strictMono_change π' h
    show x + a * (π.change π' x - x) < y + a * (π.change π' y - y)
    rcases ha.1.eq_or_lt with rfl | ha0
    · simpa using h
    · nlinarith [ha.2]
  refine ⟨fun w w' h => ?_, fun q => ?_⟩
  · obtain ⟨h1, h2⟩ := Complex.ext_iff.1 h
    simp only [slideMap] at h1 h2
    rw [h2] at h1
    exact Complex.ext ((hmono _ (hc w'.im)).injective h1) h2
  · set a := c q.im
    set N := max (2 * (n : ℝ) + 3) |q.re|
    have hN : 2 * (n : ℝ) + 3 ≤ N := le_max_left _ _
    have hq : |q.re| ≤ N := le_max_right _ _
    have hN0 : (0 : ℝ) ≤ N := (abs_nonneg _).trans hq
    have hfix : ∀ x : ℝ, 2 * (n : ℝ) + 3 ≤ |x| → x + a * (π.change π' x - x) = x := fun x hx => by
      rw [π.change_of_abs_ge π' hx]; ring
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show -N ≤ N by linarith)
      (f := fun x => x + a * (π.change π' x - x))
      (continuous_id.add (continuous_const.mul
        ((π.contDiff_change π').continuous.sub continuous_id))).continuousOn
      (show q.re ∈ Icc (-N + a * (π.change π' (-N) - -N)) (N + a * (π.change π' N - N)) by
        rw [hfix (-N) (by rw [abs_neg, abs_of_nonneg hN0]; exact hN),
          hfix N (by rw [abs_of_nonneg hN0]; exact hN)]
        exact abs_le.1 hq)
    exact ⟨⟨x, q.im⟩, Complex.ext hx rfl⟩

/-- The share of the change at a time and a height. -/
def slideShare (t y : ℝ) : ℝ :=
  smoothStep (1 / 3) (2 / 3) t * slideCutoff y

theorem slideShare_mem (t y : ℝ) : slideShare t y ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothStep_nonneg ..) (slideCutoff_mem y).1,
    mul_le_one₀ (smoothStep_le_one ..) (slideCutoff_mem y).1 (slideCutoff_mem y).2⟩

theorem injective_fderiv_slideMap (t : ℝ) (w : ℂ) :
    Function.Injective (fderiv ℝ (fun w : ℂ => π.slideMap π' (slideShare t w.im) w) w) := by
  set c : ℝ → ℝ := slideShare t
  have hc : ContDiff ℝ ∞ c := contDiff_const.mul contDiff_slideCutoff
  have hη := π.contDiff_change π'
  set η' := deriv (π.change π') w.re
  have hη' : 0 ≤ η' := (π.strictMono_change π').monotone.deriv_nonneg
  set D : ℂ →L[ℝ] ℂ :=
    ((1 - c w.im) + c w.im * η') • Complex.reCLM.smulRight (1 : ℂ) +
      (deriv c w.im * (π.change π' w.re - w.re)) • Complex.imCLM.smulRight (1 : ℂ) +
      Complex.imCLM.smulRight Complex.I
  have hd : HasFDerivAt (fun w : ℂ => π.slideMap π' (c w.im) w) D w := by
    have hre : HasFDerivAt (fun w : ℂ => w.re + c w.im * (π.change π' w.re - w.re))
        (Complex.reCLM + (c w.im • ((η' • Complex.reCLM) - Complex.reCLM) +
          (π.change π' w.re - w.re) • (deriv c w.im • Complex.imCLM))) w :=
      Complex.reCLM.hasFDerivAt.add
        (((hc.differentiable (by simp) w.im).hasDerivAt.comp_hasFDerivAt w
          Complex.imCLM.hasFDerivAt).mul
        (((hη.differentiable (by simp) w.re).hasDerivAt.comp_hasFDerivAt w
          Complex.reCLM.hasFDerivAt).sub Complex.reCLM.hasFDerivAt))
    have h := (hre.smul_const (1 : ℂ)).add
        (Complex.imCLM.hasFDerivAt (x := w) |>.smul_const Complex.I)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    · ext v
      simp [D]
      ring
    · apply Complex.ext <;> simp [slideMap]
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hi : v.im = 0 := by simpa [D] using congrArg Complex.im hv
  have hr : ((1 - c w.im) + c w.im * η') * v.re = 0 := by
    simpa [D, hi] using congrArg Complex.re hv
  have hpos : 0 < (1 - c w.im) + c w.im * η' := by
    obtain ⟨h0, h1⟩ := slideShare_mem t w.im
    rcases h1.eq_or_lt with h1 | h1
    · have hη0 : 0 < η' := by
        have hx : HasDerivAt (π.change π') _ w.re :=
          (π'.contDiff_profile.differentiable (by simp) _).hasDerivAt.comp w.re
            (π.profileHomeo.contDiff_symm_deriv (fun x => (π.deriv_profile_pos x).ne')
              (fun x => (π.contDiff_profile.differentiable (by simp) x).hasDerivAt)
              π.contDiff_profile |>.differentiable (by simp) w.re).hasDerivAt
        have hinv : deriv π.profile (π.profileHomeo.symm w.re) *
            deriv π.profileHomeo.symm w.re = 1 := by
          have h := (π.contDiff_profile.differentiable (by simp)
            (π.profileHomeo.symm w.re)).hasDerivAt.comp w.re
            (π.profileHomeo.contDiff_symm_deriv (fun x => (π.deriv_profile_pos x).ne')
              (fun x => (π.contDiff_profile.differentiable (by simp) x).hasDerivAt)
              π.contDiff_profile |>.differentiable (by simp) w.re).hasDerivAt
          rw [show π.profile ∘ π.profileHomeo.symm = id from
            funext π.profileHomeo.apply_symm_apply] at h
          exact h.unique (hasDerivAt_id _)
        have hs : 0 < deriv π.profileHomeo.symm w.re :=
          pos_of_mul_pos_right (hinv ▸ one_pos) (π.deriv_profile_pos _).le
        rw [show η' = _ from hx.deriv]
        exact mul_pos (π'.deriv_profile_pos _) hs
      simp only [c] at *
      rw [h1]
      simpa using hη0
    · have : c w.im < 1 := h1
      nlinarith
  exact Complex.ext ((mul_eq_zero.1 hr).resolve_left hpos.ne') hi

/-- The motion of the straight slides. -/
def slideMotion : PlaneMotion :=
  PlaneMotion.ofBijective (fun t w => π.slideMap π' (slideShare t w.im) w)
    (by
      have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re + smoothStep (1 / 3) (2 / 3) p.1 *
          slideCutoff p.2.im * (π.change π' p.2.re - p.2.re) :=
        (Complex.reCLM.contDiff.comp contDiff_snd).add
          ((((contDiff_smoothStep _ _).comp contDiff_fst).mul
            (contDiff_slideCutoff.comp (Complex.imCLM.contDiff.comp contDiff_snd))).mul
          (((π.contDiff_change π').comp (Complex.reCLM.contDiff.comp contDiff_snd)).sub
            (Complex.reCLM.contDiff.comp contDiff_snd)))
      rw [show (fun p : ℝ × ℂ => π.slideMap π' (slideShare p.1 p.2.im) p.2) =
          fun p : ℝ × ℂ => Complex.equivRealProdCLM.symm
            (p.2.re + smoothStep (1 / 3) (2 / 3) p.1 * slideCutoff p.2.im *
              (π.change π' p.2.re - p.2.re), p.2.im)
        from funext fun p => by apply Complex.ext <;> simp [slideMap, slideShare]]
      exact Complex.equivRealProdCLM.symm.contDiff.comp
        (h.prodMk (Complex.imCLM.contDiff.comp contDiff_snd)))
    (fun t => π.bijective_slideMap π' (slideShare_mem t))
    (π.injective_fderiv_slideMap π')
    (fun t ht w => by
      rw [slideShare, smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (by linarith)]
      apply Complex.ext <;> simp [slideMap])
    (fun t ht => by
      simp only [slideShare]
      rw [smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (by linarith),
        smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (by norm_num)])
    ⟨2 * (n : ℝ) + 3 + 2, fun t w hw => by
      by_cases hy : 2 ≤ |w.im|
      · apply Complex.ext <;> simp [slideMap, slideShare, slideCutoff_of_abs_ge hy]
      · have hx : 2 * (n : ℝ) + 3 ≤ |w.re| := by
          linarith [Complex.norm_le_abs_re_add_abs_im w, not_le.1 hy]
        apply Complex.ext <;> simp [slideMap, π.change_of_abs_ge π' hx]⟩

theorem slideMotion_apply (t : ℝ) (w : ℂ) :
    π.slideMotion π' t w = π.slideMap π' (slideShare t w.im) w :=
  rfl

theorem slideShare_of_im {t : ℝ} {w : ℂ} (h : |w.im| ≤ 1) :
    slideShare t w.im = smoothStep (1 / 3) (2 / 3) t := by
  rw [slideShare, slideCutoff_of_abs_le h, mul_one]

/-- The end of the slide represents the identity between the two placed spheres. -/
theorem represents_slideMotion {S : ParametrizedSurface} (P : StandardSphere S n) :
    (π.model P).Represents (π'.model P) ⟨Homeomorph.refl _, isDiscHomeo_refl⟩
      ((π.slideMotion π').sphereDiffeo 1) := by
  obtain ⟨R, hR⟩ := π.exists_abs_change_sub_le π'
  let c : unitInterval → ℝ → ℝ := fun σ y => (1 - σ.1) + σ.1 * slideCutoff y
  have hc : ∀ σ y, c σ y ∈ Icc (0 : ℝ) 1 := fun σ y => by
    obtain ⟨a, b⟩ := slideCutoff_mem y
    obtain ⟨a', b'⟩ := σ.2
    constructor <;> simp only [c] <;> nlinarith
  refine represents_sphereDiffeo π π' P P (e := id) (fun z => rfl) (π.slideMotion π')
    (fun σ w => π.slideMap π' (c σ w.im) w) ?_ (fun σ => π.bijective_slideMap π' (hc σ))
    (R := max R 0) (fun σ w => ?_) (fun z => ?_) (fun w => ?_) fun i hi => ?_
  · have := (π.contDiff_change π').continuous
    have := contDiff_slideCutoff.continuous
    have h1 : Continuous fun p : unitInterval × ℂ => p.2.re + c p.1 p.2.im *
        (π.change π' p.2.re - p.2.re) := by
      simp only [c]
      fun_prop
    exact (Complex.equivRealProdCLM.symm.continuous.comp
      (h1.prodMk (Complex.continuous_im.comp continuous_snd))).congr fun p => by
        apply Complex.ext <;> simp [slideMap]
  · have e : π.slideMap π' (c σ w.im) w - w = ((c σ w.im * (π.change π' w.re - w.re) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [slideMap]
    show ‖π.slideMap π' (c σ w.im) w - w‖ ≤ _
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc σ w.im).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc σ w.im).2).trans
      ((hR _).trans (le_max_left _ _))
  · apply Complex.ext <;> simp [slideMap, c, change_profile]
  · show π.slideMap π' (c 1 w.im) w = π.slideMotion π' 1 w
    rw [slideMotion_apply]
    congr 1
    simp only [c, slideShare,
      smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
    simp
  · filter_upwards [(isOpen_lt Complex.continuous_im.abs continuous_const).mem_nhds
      (show |((π.pos i : ℂ)).im| < 1 by simp)] with w hw σ
    have hw' : |w.im| ≤ 1 := le_of_lt hw
    show π.slideMap π' (c σ w.im) w = π.slideMap π' (c 0 w.im) w
    simp [c, slideCutoff_of_abs_le hw']

end Placement

variable {C : Type u}

/-- The row `Y` has positive entries coloured `l` at the places of `π`, framed across the line. -/
def IsPlacedRow {n : ℕ} (π : Placement n) (l : Fin n → C)
    (Y : FreeMonoidalCategory (C × Bool)) : Prop :=
  ((RibbonDiagramB.places Y).zip (RibbonDiagramB.ends Y)).map
      (fun z => (z.1.app (1 / 2, 1 / 2), z.1.lin (1, 0), z.2)) =
    List.ofFn fun k => (((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), (l k, true))

variable [Category.{v} C] {n : ℕ} {π π' : Placement n} {l : Fin n → C}
  {Y Y' : FreeMonoidalCategory (C × Bool)}

omit [Category.{v} C] in
theorem IsPlacedRow.length_ends (h : IsPlacedRow π l Y) :
    (RibbonDiagramB.ends Y).length = n := by
  have e := congrArg List.length h
  simpa [RibbonDiagramB.length_places] using e

omit [Category.{v} C] in
theorem IsPlacedRow.ends_ne_nil (h : IsPlacedRow π l Y) (hn : n ≠ 0) :
    RibbonDiagramB.ends Y ≠ [] := fun e => hn (by rw [← h.length_ends, e]; rfl)

variable [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Its points. -/
theorem IsPlacedRow.boundary_pts (h : IsPlacedRow π l Y) :
    (RibbonDiagramB.boundary Y).pts = range fun k : Fin n =>
      ((((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), l k, true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) := by
  ext a
  rw [RibbonDiagramB.boundary_pts_eq, mem_iUnion₂]
  have key : a ∈ ((RibbonDiagramB.places Y).zip (RibbonDiagramB.ends Y)).map
      (fun z => (z.1.app (1 / 2, 1 / 2), z.1.lin (1, 0), z.2)) ↔
      a ∈ List.ofFn fun k : Fin n =>
        (((1 / 2 : ℝ), π.pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), (l k, true)) := by
    rw [show _ = _ from h]
  simp only [List.mem_map, List.mem_ofFn] at key
  refine Iff.trans ?_ (key.trans ?_)
  · exact ⟨fun ⟨z, hz, b, hb, e⟩ => ⟨z, hz, by rw [← e]; obtain rfl := hb; rfl⟩,
      fun ⟨z, hz, e⟩ => ⟨z, hz, _, rfl, e⟩⟩
  · rfl

/-- The figure of a rebracketing is made of straight slides. -/
theorem figure_struct_eq_pathFigure (s : Y ⟶ Y') :
    (RibbonDiagramB.struct s : RibbonDiagramB C Y Y').figure = pathFigure
      ((((RibbonDiagramB.places Y).zip (RibbonDiagramB.places Y')).zip
        (RibbonDiagramB.ends Y)).map fun z => (Block.slide z.1.1 z.1.2, z.2)) := by
  rw [pathFigure, RibbonDiagramB.figure]
  refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup₂_le fun z hz => ?_)
  · exact le_iSup₂_of_le _ (List.mem_map_of_mem hz) le_rfl
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact le_iSup₂_of_le y hy le_rfl

/-- **The figure of a change of placement.** -/
theorem figure_struct_eq_slideMotion (h : IsPlacedRow π l Y) (h' : IsPlacedRow π' l Y')
    (s : Y ⟶ Y') :
    (RibbonDiagramB.struct s : RibbonDiagramB C Y Y').figure =
      (RibbonDiagramB.boundary Y).cylinder.map (motionMap (π.slideMotion π')) := by
  rw [figure_struct_eq_pathFigure]
  have hlenY := RibbonDiagramB.length_places Y
  have hlenY' := RibbonDiagramB.length_places Y'
  have hn := h.length_ends
  have hn' := h'.length_ends
  have hc : ∀ y : ℝ, faceCoord (1 / 2, y + 1 / 2) = (y : ℂ) := fun y => by
    apply Complex.ext <;> simp [faceCoord]
  have hfacts : ∀ z ∈ (((RibbonDiagramB.places Y).zip (RibbonDiagramB.places Y')).zip
      (RibbonDiagramB.ends Y)), ∃ i < n,
      z.1.1.app (1 / 2, 1 / 2) = (1 / 2, π.pos i + 1 / 2) ∧ z.1.1.lin (1, 0) = (1, 0) ∧
      z.1.2.app (1 / 2, 1 / 2) = (1 / 2, π'.pos i + 1 / 2) ∧ z.1.2.lin (1, 0) = (1, 0) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_zip, hlenY, hlenY', hn, hn', min_self] at hi
    have e := List.getElem_of_eq h (i := i) (by simp [hlenY, hn, hi])
    have e' := List.getElem_of_eq h' (i := i) (by simp [hlenY', hn', hi])
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, Prod.mk.injEq] at e e'
    exact ⟨i, hi, by simpa using e.1, by simpa using e.2.1, by simpa using e'.1,
      by simpa using e'.2.1⟩
  have hconvex : ∀ {m m' : Block} {a a' : ℝ}, m.app (1 / 2, 1 / 2) = (1 / 2, a + 1 / 2) →
      m'.app (1 / 2, 1 / 2) = (1 / 2, a' + 1 / 2) → m.lin (1, 0) = (1, 0) →
      m'.lin (1, 0) = (1, 0) → ∀ t, (Block.slide m m' t).app (1 / 2, 1 / 2) =
        (1 / 2, (a + smoothStep (1 / 3) (2 / 3) t * (a' - a)) + 1 / 2) ∧
        (Block.slide m m' t).lin (1, 0) = (1, 0) := by
    intro m m' a a' h1 h2 h3 h4 t
    rw [Prod.ext_iff] at h1 h2 h3 h4
    simp only [Block.app_fst, Block.app_snd, Block.lin_fst, Block.lin_snd] at h1 h2 h3 h4
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩ <;>
      simp only [Block.app_fst, Block.app_snd, Block.lin_fst, Block.lin_snd, Block.slide,
        Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination (1 - smoothStep (1 / 3) (2 / 3) t) * h1.1 +
        smoothStep (1 / 3) (2 / 3) t * h2.1
    · linear_combination (1 - smoothStep (1 / 3) (2 / 3) t) * h1.2 +
        smoothStep (1 / 3) (2 / 3) t * h2.2
    · linear_combination (1 - smoothStep (1 / 3) (2 / 3) t) * h3.1 +
        smoothStep (1 / 3) (2 / 3) t * h4.1
    · linear_combination (1 - smoothStep (1 / 3) (2 / 3) t) * h3.2 +
        smoothStep (1 / 3) (2 / 3) t * h4.2
  refine pathFigure_eq_map_motionMap _ ?_ ?_ (π.slideMotion π').contDiff_toFun ?_ ?_
  · intro z hz
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz
    exact Block.contDiff_slide _ _
  · refine List.ext_getElem (by simp [hlenY, hlenY', hn, hn']) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_zip, Block.slide,
      smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
    simp
  · intro z hz t _
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨i, hi, a1, a2, a3, a4⟩ := hfacts y hy
    show π.slideMotion π' t (faceCoord ((Block.slide y.1.1 y.1.2 0).app _)) =
      faceCoord ((Block.slide y.1.1 y.1.2 t).app _)
    rw [(hconvex a1 a3 a2 a4 0).1, (hconvex a1 a3 a2 a4 t).1, hc, hc,
      smoothStep_of_le (by norm_num) (by norm_num), zero_mul, add_zero,
      Placement.slideMotion_apply, Placement.slideShare_of_im (by simp)]
    apply Complex.ext <;> simp [Placement.slideMap, π.change_pos π' hi]
  · intro z hz t _
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨i, hi, a1, a2, a3, a4⟩ := hfacts y hy
    refine ⟨1, one_pos, ?_⟩
    show fderiv ℝ (π.slideMotion π' t) (faceCoord ((Block.slide y.1.1 y.1.2 0).app _))
      (faceLin ((Block.slide y.1.1 y.1.2 0).lin _)) =
      (1 : ℝ) • faceLin ((Block.slide y.1.1 y.1.2 t).lin _)
    rw [(hconvex a1 a3 a2 a4 0).1, (hconvex a1 a3 a2 a4 0).2, (hconvex a1 a3 a2 a4 t).2, hc,
      one_smul]
    set w₀ : ℂ := ((π.pos i + smoothStep (1 / 3) (2 / 3) 0 * (π'.pos i - π.pos i) : ℝ) : ℂ)
    refine fderiv_apply_of_hasDerivAt
      (((π.slideMotion π').contDiff_apply t).differentiable (by simp) w₀) ?_
    have hline : HasDerivAt (fun s : ℝ => π.slideMotion π' t w₀ + s • faceLin (1, 0))
        (faceLin (1, 0)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (faceLin (1, 0))).const_add
        (π.slideMotion π' t w₀)
    refine hline.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
    have hs' : |s| ≤ 1 := le_of_lt (by simpa using hs)
    rw [Placement.slideMotion_apply, Placement.slideMotion_apply, faceLin_apply,
      Placement.slideShare_of_im (w := w₀ + s • (⟨(1, (0 : ℝ)).2, -(1, (0 : ℝ)).1⟩ : ℂ))
        (by simpa [w₀] using hs'),
      Placement.slideShare_of_im (w := w₀) (by simp [w₀])]
    apply Complex.ext <;> simp [Placement.slideMap, w₀]

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}
  {S : ParametrizedSurface}

/-- **Change of placement.** The identity between two placed spheres follows a morphism into a
row by the rebracketing. -/
theorem map_cylinderMor_slide (M : CGP.UnitBall.Model) (hθ : RespectsEval θ Th)
    (hproj : AllProjective C) (P : StandardSphere S n) (lab : S.index → C)
    (h : IsPlacedRow π (fun k => lab (P.order k)) Y)
    (h' : IsPlacedRow π' (fun k => lab (P.order k)) Y') (hn : n ≠ 0) (s : Y ⟶ Y')
    (u : 𝟙_ C ⟶ RibbonDiagramB.obj Y) :
    Th.functor.map (cylinderMor (π.model P) (π'.model P) (Morphism.id S) lab)
        (rowVec M hθ hproj π P lab (h.ends_ne_nil hn) h.boundary_pts u) =
      rowVec M hθ hproj π' P lab (h'.ends_ne_nil hn) h'.boundary_pts
        (u ≫ RibbonDiagramB.rowMap s) :=
  map_cylinderMor_rowVec M hθ hproj π π' P P (Morphism.id S) ⟨isDiscHomeo_refl, rfl⟩ rfl
    (π.slideMotion π') (π.represents_slideMotion π' P) (h.ends_ne_nil hn) (h'.ends_ne_nil hn) lab
    h.boundary_pts h'.boundary_pts (RibbonDiagramB.struct s) (figure_struct_eq_slideMotion h h' s) u

end BordismPresentation.ModularFunctor

end
