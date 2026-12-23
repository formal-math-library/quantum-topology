import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandSlide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SkeinAction
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Twist
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The ring round one hole of the standard surface

The annulus of the upper sheet between the radii one and two about the centre of a hole is a band,
whose middle strip lies over the annulus of the twist about that hole. The twist differs from the
twist along the band by a slide along it, so the two act alike on skeins.

## Main definitions

* `Canon.StandardSurface.holeRing`: the band.

## Main results

* `Canon.StandardSurface.isAnnularBand_holeRing`
* `Canon.StandardSurface.inducedMap_twist_eq_holeRing`
-/

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ}

/-- The radius at a height of the ring. -/
def ringRadius (s : ℝ) : ℝ := 3 / 2 + Real.arctan (2 * s) / Real.pi

/-- The horizontal coordinates of a point of the ring. -/
def ringPlane (k : ℕ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (holeAbscissa k - ringRadius u.2 * Real.cos (2 * Real.pi * u.1),
    -(ringRadius u.2 * Real.sin (2 * Real.pi * u.1)))

variable (g) in
/-- The band of the upper sheet round a hole. -/
def holeRing (k : ℕ) (u : ℝ × ℝ) : Surface g := lift g true (ringPlane k u)

/-- The radii are between one and two. -/
theorem ringRadius_mem (s : ℝ) : ringRadius s ∈ Ioo (1 : ℝ) 2 := by
  have hπ := Real.pi_pos
  constructor <;> simp only [ringRadius] <;>
    have h1 := Real.neg_pi_div_two_lt_arctan (2 * s) <;>
    have h2 := Real.arctan_lt_pi_div_two (2 * s)
  · have : -(1 / 2) < Real.arctan (2 * s) / Real.pi := by
      rw [lt_div_iff₀ hπ]; linarith
    linarith
  · have : Real.arctan (2 * s) / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ hπ]; linarith
    linarith

/-- The radius grows with the height. -/
theorem hasDerivAt_ringRadius (s : ℝ) :
    HasDerivAt ringRadius (2 / ((1 + (2 * s) ^ 2) * Real.pi)) s :=
  ((((hasDerivAt_id' s).const_mul 2).arctan.div_const Real.pi).const_add (3 / 2)).congr_deriv
    (by field_simp)

/-- The radius is strictly increasing. -/
theorem strictMono_ringRadius : StrictMono ringRadius :=
  strictMono_of_hasDerivAt_pos hasDerivAt_ringRadius fun s => by positivity

/-- The radius is a smooth function of the height. -/
theorem contDiff_ringRadius : ContDiff ℝ ∞ ringRadius :=
  contDiff_const.add ((Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)).div_const _)

/-- The heights of the middle strip are those of the annulus of the twist. -/
theorem ringRadius_half : ringRadius (1 / 2) = 7 / 4 ∧ ringRadius (-(1 / 2)) = 5 / 4 := by
  constructor <;> simp [ringRadius, Real.arctan_one, Real.arctan_neg] <;> field_simp <;> norm_num

/-- The squared distance of a point of the ring to the centre. -/
theorem sq_ringPlane (k : ℕ) (u : ℝ × ℝ) :
    ((ringPlane k u).1 - holeAbscissa k) ^ 2 + (ringPlane k u).2 ^ 2 = ringRadius u.2 ^ 2 := by
  simp only [ringPlane]
  linear_combination ringRadius u.2 ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * u.1)

/-- The ring lies over the open planar domain. -/
theorem profile_ringPlane_pos (hk : k < g) (u : ℝ × ℝ) :
    0 < profile g !₂[(ringPlane k u).1, (ringPlane k u).2, 0] := by
  obtain ⟨h1, h2⟩ := ringRadius_mem u.2
  have hsq := sq_ringPlane k u
  set w := ringPlane k u
  set r := ringRadius u.2
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hc : holeAbscissa k = 3 * ((k : ℝ) + 1) := rfl
  have hu : -r ≤ w.1 - holeAbscissa k ∧ w.1 - holeAbscissa k ≤ r := by
    constructor <;> nlinarith [sq_nonneg w.2]
  refine profile_pos_iff.2 fun l => ?_
  cases l with
  | none =>
    simp [factor]
    nlinarith
  | some l =>
    simp [factor]
    rcases eq_or_ne (l : ℕ) k with hl | hl
    · rw [hl, ← hc]
      nlinarith
    · set d : ℝ := 3 * (((l : ℕ) : ℝ) + 1) - holeAbscissa k with hd
      have e : (w.1 - 3 * (((l : ℕ) : ℝ) + 1)) ^ 2 + w.2 ^ 2 =
          r ^ 2 - 2 * (w.1 - holeAbscissa k) * d + d ^ 2 := by
        rw [← hsq, hd]; ring
      rw [e]
      have hd3 : 3 ≤ |d| := by
        rcases Nat.lt_or_ge (l : ℕ) k with h | h
        · have : ((l : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast h
          rw [abs_of_nonpos (by rw [hd, hc]; linarith), hd, hc]
          linarith
        · have : (k : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast (by omega : k + 1 ≤ (l : ℕ))
          rw [abs_of_nonneg (by rw [hd, hc]; linarith), hd, hc]
          linarith
      have hud : (w.1 - holeAbscissa k) * d ≤ r * |d| := by
        rcases le_total 0 d with h | h
        · rw [abs_of_nonneg h]; nlinarith
        · rw [abs_of_nonpos h]; nlinarith
      nlinarith [sq_abs d]

/-- The ring lies over the planar region. -/
theorem inRegion_ringPlane (hk : k < g) (u : ℝ × ℝ) : InRegion g (ringPlane k u) :=
  fun l => (profile_pos_iff.1 (profile_ringPlane_pos hk u) l).le

/-- The coordinates of the points of the ring. -/
theorem incl_holeRing (hk : k < g) (u : ℝ × ℝ) : incl (holeRing g k u) =
    !₂[(ringPlane k u).1, (ringPlane k u).2,
      √(profile g !₂[(ringPlane k u).1, (ringPlane k u).2, 0])] := by
  simpa [holeRing, sign] using incl_lift true (inRegion_ringPlane hk u)

/-- A point of the ring seen from above. -/
theorem plane_holeRing (hk : k < g) (u : ℝ × ℝ) : plane (holeRing g k u) = ringPlane k u := by
  simp [plane, incl_holeRing hk]

/-- The horizontal coordinates of the ring are smooth. -/
theorem contDiff_ringPlane (k : ℕ) : ContDiff ℝ ∞ (ringPlane k) := by
  have hr : ContDiff ℝ ∞ fun v : ℝ × ℝ => ringRadius v.2 :=
    contDiff_ringRadius.comp contDiff_snd
  exact (contDiff_const.sub (hr.mul (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_fst)))).prodMk
    (hr.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).neg

/-- The plane projection of the ring turns clockwise. -/
theorem det_fderiv_ringPlane (k : ℕ) (u : ℝ × ℝ) :
    LinearMap.det (fderiv ℝ (ringPlane k) u).toLinearMap < 0 := by
  set d := 2 / ((1 + (2 * u.2) ^ 2) * Real.pi)
  set r := ringRadius u.2
  set θ := 2 * Real.pi * u.1
  have hr : HasFDerivAt (fun v : ℝ × ℝ => ringRadius v.2) (d • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    (hasDerivAt_ringRadius u.2).comp_hasFDerivAt u hasFDerivAt_snd
  have hθ : HasFDerivAt (fun v : ℝ × ℝ => 2 * Real.pi * v.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := hasFDerivAt_fst.const_mul _
  have hd : HasFDerivAt (ringPlane k)
      ((-(r • (-Real.sin θ) • ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          Real.cos θ • (d • ContinuousLinearMap.snd ℝ ℝ ℝ))).prod
        (-(r • Real.cos θ • ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          Real.sin θ • (d • ContinuousLinearMap.snd ℝ ℝ ℝ)))) u :=
    ((hr.mul hθ.cos).const_sub (holeAbscissa k)).prodMk (hr.mul hθ.sin).neg
  rw [hd.fderiv, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  have hd0 : 0 < d := by positivity
  have hr0 : 0 < r := lt_trans one_pos (ringRadius_mem u.2).1
  have hs := Real.sin_sq_add_cos_sq θ
  have : 0 < 2 * Real.pi * r * d := by positivity
  nlinarith [mul_pos Real.pi_pos (mul_pos hr0 hd0)]

/-- The band round a hole is a band. -/
theorem isAnnularBand_holeRing (hk : k < g) : IsAnnularBand (𝓡 2) (holeRing g k) := by
  have hπ : plane (g := g) ∘ holeRing g k = ringPlane k := funext (plane_holeRing hk)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (holeRing g k) := by
    refine contMDiff_of_incl ?_
    rw [show incl ∘ holeRing g k = fun u => (!₂[(ringPlane k u).1, (ringPlane k u).2,
      √(profile g !₂[(ringPlane k u).1, (ringPlane k u).2, 0])] : Space) from
        funext (incl_holeRing hk)]
    refine ContDiff.contMDiff (contDiff_piLp' 2 fun i => ?_)
    have h1 := contDiff_ringPlane k
    have hq : ContDiff ℝ ∞ fun u : ℝ × ℝ =>
        (!₂[(ringPlane k u).1, (ringPlane k u).2, 0] : Space) := by
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i
      · simpa using h1.fst
      · simpa using h1.snd
      · simpa using contDiff_const
    fin_cases i
    · simpa using h1.fst
    · simpa using h1.snd
    · simpa using contDiff_iff_contDiffAt.2 fun u =>
        (((contDiff_profile g).comp hq).contDiffAt).sqrt (profile_ringPlane_pos hk u).ne'
  refine ⟨hsm, fun x s => ?_, fun p q h => ?_, fun u => ?_⟩
  · simp [holeRing, ringPlane, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have e : ringPlane k p = ringPlane k q := by rw [← plane_holeRing hk, h, plane_holeRing hk]
    have hp := (ringRadius_mem p.2).1
    have hr : p.2 = q.2 := by
      refine strictMono_ringRadius.injective ?_
      have := sq_ringPlane k p
      rw [e, sq_ringPlane] at this
      nlinarith [(ringRadius_mem q.2).1]
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    simp only [ringPlane, hr, sub_right_inj, neg_inj] at e₁ e₂
    have hne : ringRadius q.2 ≠ 0 := (lt_trans one_pos (ringRadius_mem q.2).1).ne'
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hne e₁) (mul_left_cancel₀ hne e₂))
    exact ⟨hr, -m, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linear_combination -hm)⟩
  · have h := mfderiv_comp u (contMDiff_plane.mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) (holeRing g k u))
      (hsm.mdifferentiable (by simp) u)
    rw [hπ, mfderiv_eq_fderiv] at h
    have hdet : Injective (fderiv ℝ (ringPlane k) u) :=
      ((LinearMap.isUnit_iff_isUnit_det _).2 (det_fderiv_ringPlane k u).ne.isUnit |>
        (Module.End.isUnit_iff _).1).1
    have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (holeRing g k) u) := fun v w hvw =>
      hdet ((congrArg (fun L => L v) h).trans
        ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) (holeRing g k u)) hvw).trans
          (congrArg (fun L => L w) h).symm))
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (holeRing g k) u
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hi⟩

/-- The amount of the turn of the twist at a height of the ring, less that of the band. -/
def ringDefect (n : ℤ) (s : ℝ) : ℝ :=
  n * Real.smoothTransition ((ringRadius s ^ 2 - (5 / 4) ^ 2) / ((7 / 4) ^ 2 - (5 / 4) ^ 2)) -
    n * Band.step s

/-- The defect vanishes beyond the middle strip. -/
theorem ringDefect_eq_zero (n : ℤ) {s : ℝ} (hs : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    ringDefect n s = 0 := by
  obtain ⟨h1, h2⟩ := ringRadius_half
  have hpos := (ringRadius_mem s).1
  rcases lt_or_ge s (-(1 / 2)) with h | h
  · have := strictMono_ringRadius h
    rw [h2] at this
    rw [ringDefect, Real.smoothTransition.zero_of_nonpos, Band.step,
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    · simp
    · refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
      nlinarith
  · have h' : 1 / 2 < s := not_le.1 fun h' => hs ⟨h, h'⟩
    have := strictMono_ringRadius h'
    rw [h1] at this
    rw [ringDefect, Real.smoothTransition.one_of_one_le, Band.step,
      Real.smoothTransition.one_of_one_le (by linarith)]
    · simp
    · rw [one_le_div (by norm_num)]
      nlinarith

/-- The twist about a hole is the twist along the ring followed by a slide along it. -/
theorem twist_eq_slide_holeRing (hk : k < g) (n : ℤ) (p : Surface g) :
    twist g k.lt_succ_self hk n p =
      Band.slide (holeRing g k) (ringDefect n) (Band.twist (holeRing g k) n p) := by
  have he := isAnnularBand_holeRing hk
  have hkk : k < k + 1 := k.lt_succ_self
  have hc : centreBetween k (k + 1) = holeAbscissa k := by
    simp [centreBetween, holeAbscissa]; ring
  have hin : innerRadius k (k + 1) = 5 / 4 := by
    simp [innerRadius, hc, holeAbscissa]; ring
  have hout : outerRadius k (k + 1) = 7 / 4 := by
    simp [outerRadius, hc, holeAbscissa]; ring
  show twistMap g k (k + 1) n p = _
  by_cases hp : p ∈ range (holeRing g k)
  · obtain ⟨u, rfl⟩ := hp
    rw [Band.twist_apply he, Band.slide_apply he]
    have hz : 0 < incl (holeRing g k u) 2 := by
      simp [incl_holeRing hk, profile_ringPlane_pos hk u]
    rw [twistMap, if_pos hz, plane_holeRing hk]
    show _ = lift g true _
    congr 1
    have hsd : sqDist k (k + 1) (ringPlane k u) = ringRadius u.2 ^ 2 := by
      rw [sqDist, hc, sq_ringPlane]
    have hang : angle k (k + 1) n (ringPlane k u) =
        2 * Real.pi * (n * Band.step u.2 + ringDefect n u.2) := by
      rw [angle, hsd, hin, hout, ringDefect]; ring
    simp only [turn, Band.shear, ringPlane, hc]
    rw [show angle k (k + 1) n (holeAbscissa k - ringRadius u.2 * Real.cos (2 * Real.pi * u.1),
        -(ringRadius u.2 * Real.sin (2 * Real.pi * u.1))) = _ from hang,
      show 2 * Real.pi * (u.1 + n * Band.step u.2 + ringDefect n u.2) = 2 * Real.pi * u.1 +
        2 * Real.pi * (n * Band.step u.2 + ringDefect n u.2) by ring,
      Real.cos_add, Real.sin_add]
    ext <;> simp <;> ring
  · rw [Band.twist_of_notMem hp, Band.slide_of_notMem hp]
    refine twistMap_eq_self hkk n ?_
    by_contra hcon
    simp only [not_or, not_le, hin, hout] at hcon
    obtain ⟨hz, h1, h2⟩ := hcon
    rw [sqDist, hc] at h1 h2
    set a := (plane p).1 - holeAbscissa k
    set b := (plane p).2
    set r := √(a ^ 2 + b ^ 2) with hr
    have hr1 : 5 / 4 < r := by rw [hr]; exact Real.lt_sqrt_of_sq_lt h1
    have hr2 : r < 7 / 4 := by rw [hr]; exact (Real.sqrt_lt' (by norm_num)).2 h2
    have hπ := Real.pi_pos
    obtain ⟨s, hs⟩ : ∃ s, ringRadius s = r := by
      refine ⟨Real.tan (Real.pi * (r - 3 / 2)) / 2, ?_⟩
      rw [ringRadius, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.arctan_tan (by nlinarith)
        (by nlinarith)]
      field_simp
      ring
    obtain ⟨x, hx⟩ : ∃ x : ℝ, Circle.exp (2 * Real.pi * x) =
        ⟨⟨-a / r, -b / r⟩, mem_sphere_zero_iff_norm.2 (by
          have h0 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
          rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
          field_simp
          linarith)⟩ := by
      refine ⟨Complex.arg ⟨-a / r, -b / r⟩ / (2 * Real.pi), ?_⟩
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact Circle.exp_arg ⟨_, _⟩
    have hcs := congrArg (fun z : Circle => ((z : ℂ).re, (z : ℂ).im)) hx
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Prod.mk.injEq] at hcs
    refine hp ⟨(x, s), ?_⟩
    rw [holeRing, show ringPlane k (x, s) = plane p from ?_]
    · exact lift_plane (by simp [sign, hz.le])
    have hr0 : r ≠ 0 := by linarith
    simp only [ringPlane, hs, hcs.1, hcs.2]
    refine Prod.ext ?_ ?_
    · show holeAbscissa k - r * (-a / r) = (plane p).1
      field_simp
      ring
    · show -(r * (-b / r)) = (plane p).2
      field_simp
      rfl

/-- A map which is a slide after another acts on skeins as that one. -/
theorem inducedMap_slide_comp {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {o : ManifoldOrientation (𝓡 2) M} {R : Type*} [CommRing R] (A : Rˣ) {e : ℝ × ℝ → M}
    (he : IsAnnularBand (𝓡 2) e) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hsupp : ∀ s ∉ Icc (-(1 / 2) : ℝ) (1 / 2), ρ s = 0) {φ T : M → M}
    (hφ : ContMDiff (𝓡 2) (𝓡 2) ∞ φ) (hφi : Injective φ) (hφo : IsOrientationPreserving o o φ)
    (hT : ContMDiff (𝓡 2) (𝓡 2) ∞ T) (hTi : Injective T) (hTs : Surjective T)
    (hTo : IsOrientationPreserving o o T) (h : ∀ z, φ z = Band.slide e ρ (T z))
    (x : SkeinAlgebra o R A) :
    SkeinAlgebra.inducedMap R A hφ hφi hφo x = SkeinAlgebra.inducedMap R A hT hTi hTo x := by
  have hfam := Band.contMDiff_slide_family he hρ hsupp
  have hfam' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun p : ℝ × M => Band.slide e (fun s => -p.1 * ρ s) p.2 :=
    hfam.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  set S := Band.slide e ρ
  have hinv : ∀ t x, Band.slide e (fun s => -t * ρ s)
      (Band.slide e (fun s => t * ρ s) x) = x := fun t x => by
    rw [Band.slide_slide he]
    simpa using Band.slide_zero he x
  have hinv' : ∀ t x, Band.slide e (fun s => t * ρ s)
      (Band.slide e (fun s => -t * ρ s) x) = x := fun t x => by
    simpa using hinv (-t) x
  have hiso : IsSmoothlyIsotopicToId (𝓡 2) (∅ : Set M) S :=
    ⟨fun p => Band.slide e (fun s => p.1 * ρ s) p.2,
      fun p => Band.slide e (fun s => -p.1 * ρ s) p.2, hfam, hfam',
      fun t x => hinv t x, fun t x => hinv' t x, fun _ _ h => h.elim,
      fun x => by simpa using Band.slide_zero he x, fun x => by simp [S]⟩
  have hS : ContMDiff (𝓡 2) (𝓡 2) ∞ S := by
    simpa [S, Function.comp_def] using
      hfam.comp ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id)
  have hSi : Injective S := LeftInverse.injective (g := Band.slide e fun s => -1 * ρ s)
    fun x => by simpa [S] using hinv 1 x
  have hSo : IsOrientationPreserving o o S := fun x => by
    obtain ⟨y, rfl⟩ := hTs x
    refine PreservesOrientationAt.of_comp_right (g := S) (hTo y) ?_
      (hS.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
    rw [show S ∘ T = φ from funext fun z => (h z).symm]
    exact hφo y
  calc _ = SkeinAlgebra.inducedMap R A hS hSi hSo
        (SkeinAlgebra.inducedMap R A hT hTi hTo x) := by
        rw [← SkeinAlgebra.map_map]
        congr 2
        exact funext h
    _ = _ := SkeinAlgebra.map_apply_of_isSmoothlyIsotopicToId _ _ _ hiso _

/-- The twist about a hole acts on skeins as the twist along the ring. -/
theorem inducedMap_twist_eq_holeRing (hk : k < g) (n : ℤ)
    (o : ManifoldOrientation (𝓡 2) (Surface g))
    {R : Type*} [CommRing R] (A : Rˣ) (x : SkeinAlgebra o R A) :
    SkeinAlgebra.inducedMap R A (twist g k.lt_succ_self hk n).contMDiff
        (twist g k.lt_succ_self hk n).injective
        (isOrientationPreserving_of_eventuallyEq_id o _
          (twist_eventuallyEq_id k.lt_succ_self hk n)) x =
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist (isAnnularBand_holeRing hk) n)
        (Band.twistHomeomorph (isAnnularBand_holeRing hk) n).injective
        (Band.isOrientationPreserving_twist o (isAnnularBand_holeRing hk) n) x :=
  inducedMap_slide_comp A (isAnnularBand_holeRing hk) (ρ := ringDefect n)
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_ringRadius.pow 2).sub contDiff_const).div_const _))).sub
        (contDiff_const.mul Band.contDiff_step))
    (fun _ hs => ringDefect_eq_zero n hs) _ _ _ _ _
    (Band.twistHomeomorph (isAnnularBand_holeRing hk) n).surjective _
    (twist_eq_slide_holeRing hk n) x

end Canon.StandardSurface

end
