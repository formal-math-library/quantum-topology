/-
Bands of the upper sheet about circles round consecutive holes.
-/
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleRing
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.RangeCurve
import Canon.Surface.Wajnryb.Proofs.Relations.BandSigns

/-!
# The bands about the circles round consecutive holes

The annulus of width one about the middle circle round consecutive holes, run through clockwise,
is a positive band of the upper sheet. The planar twist by `n` turns about these holes is joined
by slides along the band to the twist along it by `-n` turns.

## Main definitions

* `Canon.StandardSurface.holesBand`: the band.

## Main results

* `Canon.StandardSurface.isAnnularBand_holesBand`,
  `Canon.StandardSurface.isOrientationPreserving_holesBand`
* `Canon.StandardSurface.exists_family_holesBand`: the isotopy to the planar twist.
-/

noncomputable section

open Set Filter
open scoped Manifold Topology ContDiff unitInterval

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Torus (planeManifoldOrientation)

variable {g i j : ℕ}

/-- The radius at a height of the band. -/
def roundRadius (i j : ℕ) (s : ℝ) : ℝ := middleRadius i j - 3 / 2 + ringRadius s

/-- The horizontal coordinates of a point of the band. -/
def roundPlane (i j : ℕ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (centreBetween i j + roundRadius i j u.2 * Real.cos (2 * Real.pi * u.1),
    -(roundRadius i j u.2 * Real.sin (2 * Real.pi * u.1)))

variable (g) in
/-- The band of the upper sheet about the circle round consecutive holes, clockwise. -/
def holesBand (i j : ℕ) (u : ℝ × ℝ) : Surface g := lift g true (roundPlane i j u)

/-- The radii are those of the annulus of width one about the middle circle. -/
theorem roundRadius_mem (h : i < j) (s : ℝ) :
    0 < roundRadius i j s ∧
      roundRadius i j s ∈ Ioo (middleRadius i j - 1 / 2) (middleRadius i j + 1 / 2) := by
  obtain ⟨h1, h2⟩ := ringRadius_mem s
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [roundRadius, middleRadius, innerRadius, outerRadius, centreBetween] <;> linarith

/-- The radius increases with the height. -/
theorem strictMono_roundRadius : StrictMono (roundRadius i j) := fun _ _ h =>
  add_lt_add_right (strictMono_ringRadius h) _

/-- The squared distance of a point of the band to the centre. -/
theorem sqDist_roundPlane (u : ℝ × ℝ) :
    sqDist i j (roundPlane i j u) = roundRadius i j u.2 ^ 2 := by
  simp only [sqDist, roundPlane]
  linear_combination roundRadius i j u.2 ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * u.1)

/-- A point of a circle is at distance more than one from a point far off the circle. -/
theorem one_lt_of_one_lt_abs {r u d : ℝ} (hu0 : -r ≤ u) (hu1 : u ≤ r)
    (h : 1 < r - |d| ∨ 1 < |d| - r) : 1 < r ^ 2 - 2 * u * d + d ^ 2 := by
  have hud : u * d ≤ r * |d| := by
    rcases le_total 0 d with hd | hd
    · rw [abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_right hu1 hd
    · rw [abs_of_nonpos hd]; nlinarith
  have h2 : 1 < (r - |d|) ^ 2 := by rcases h with h | h <;> nlinarith
  nlinarith [sq_abs d]

/-- The band lies over the open planar domain. -/
theorem profile_roundPlane_pos (h : i < j) (hj : j ≤ g) (u : ℝ × ℝ) :
    0 < profile g !₂[(roundPlane i j u).1, (roundPlane i j u).2, 0] := by
  obtain ⟨hr0, hrl, hru⟩ := roundRadius_mem h u.2
  have hsq := sqDist_roundPlane (i := i) (j := j) u
  set w := roundPlane i j u
  set r := roundRadius i j u.2
  have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have hj' : (j : ℝ) ≤ g := by exact_mod_cast hj
  simp only [middleRadius, innerRadius, outerRadius] at hrl hru
  set m := centreBetween i j with hm
  have hm' : m = 3 * ((i : ℝ) + j + 1) / 2 := rfl
  simp only [sqDist, ← hm] at hsq
  have hur : -r ≤ w.1 - m ∧ w.1 - m ≤ r :=
    abs_le.1 (abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg w.2)).trans_eq hsq) hr0.le)
  refine profile_pos_iff.2 fun k => ?_
  cases k with
  | none =>
    simp [factor]
    have hm0 : 0 ≤ m := by rw [hm']; positivity
    have hlt : r + m < 3 * g + 2 := by linarith
    nlinarith
  | some k =>
    simp [factor]
    set d : ℝ := 3 * (((k : ℕ) : ℝ) + 1) - m with hd
    have e : (w.1 - 3 * (((k : ℕ) : ℝ) + 1)) ^ 2 + w.2 ^ 2 =
        r ^ 2 - 2 * (w.1 - m) * d + d ^ 2 := by
      rw [← hsq, hd]; ring
    rw [e]
    refine one_lt_of_one_lt_abs hur.1 hur.2 ?_
    rcases Nat.lt_or_ge (k : ℕ) i with hk | hk
    · have : ((k : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast hk
      exact Or.inr (lt_of_lt_of_le (by linarith) (sub_le_sub_right (neg_le_abs d) r))
    rcases Nat.lt_or_ge (k : ℕ) j with hk' | hk'
    · have h1 : ((k : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hk'
      have h2 : (i : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk
      refine Or.inl ?_
      have hd' : |d| ≤ m - 3 * i - 3 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    · have : (j : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk'
      exact Or.inr (lt_of_lt_of_le (by linarith) (sub_le_sub_right (le_abs_self d) r))

/-- The coordinates of the points of the band. -/
theorem incl_holesBand (h : i < j) (hj : j ≤ g) (u : ℝ × ℝ) : incl (holesBand g i j u) =
    !₂[(roundPlane i j u).1, (roundPlane i j u).2,
      √(profile g !₂[(roundPlane i j u).1, (roundPlane i j u).2, 0])] := by
  simpa [holesBand, sign] using incl_lift true
    (fun l => (profile_pos_iff.1 (profile_roundPlane_pos h hj u) l).le)

/-- A point of the band seen from above. -/
theorem plane_holesBand (h : i < j) (hj : j ≤ g) (u : ℝ × ℝ) :
    plane (holesBand g i j u) = roundPlane i j u := by
  simp [plane, incl_holesBand h hj]

/-- The horizontal coordinates of the band are smooth. -/
theorem contDiff_roundPlane : ContDiff ℝ ∞ (roundPlane i j) := by
  have hr : ContDiff ℝ ∞ fun v : ℝ × ℝ => roundRadius i j v.2 :=
    contDiff_const.add (contDiff_ringRadius.comp contDiff_snd)
  exact (contDiff_const.add (hr.mul (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_fst)))).prodMk
    (hr.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).neg

/-- The projection of the band keeps the orientation of the plane. -/
theorem det_fderiv_roundPlane (h : i < j) (u : ℝ × ℝ) :
    0 < LinearMap.det (fderiv ℝ (roundPlane i j) u).toLinearMap := by
  set d := 2 / ((1 + (2 * u.2) ^ 2) * Real.pi)
  set r := roundRadius i j u.2
  set θ := 2 * Real.pi * u.1
  have hr : HasFDerivAt (fun v : ℝ × ℝ => roundRadius i j v.2)
      (d • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    ((hasDerivAt_ringRadius u.2).const_add _).comp_hasFDerivAt u hasFDerivAt_snd
  have hθ : HasFDerivAt (fun v : ℝ × ℝ => 2 * Real.pi * v.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := hasFDerivAt_fst.const_mul _
  have hd : HasFDerivAt (roundPlane i j)
      (((r • (-Real.sin θ) • ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          Real.cos θ • (d • ContinuousLinearMap.snd ℝ ℝ ℝ))).prod
        (-(r • Real.cos θ • ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          Real.sin θ • (d • ContinuousLinearMap.snd ℝ ℝ ℝ)))) u :=
    ((hr.mul hθ.cos).const_add (centreBetween i j)).prodMk (hr.mul hθ.sin).neg
  rw [hd.fderiv, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  have hd0 : 0 < d := by positivity
  have hr0 : 0 < r := (roundRadius_mem h u.2).1
  have hs := Real.sin_sq_add_cos_sq θ
  nlinarith [mul_pos Real.pi_pos (mul_pos hr0 hd0)]

/-- The band is one. -/
theorem isAnnularBand_holesBand (h : i < j) (hj : j ≤ g) :
    IsAnnularBand (𝓡 2) (holesBand g i j) := by
  have hπ : plane (g := g) ∘ holesBand g i j = roundPlane i j := funext (plane_holesBand h hj)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (holesBand g i j) := by
    refine contMDiff_of_incl ?_
    rw [show incl ∘ holesBand g i j = fun u => (!₂[(roundPlane i j u).1, (roundPlane i j u).2,
      √(profile g !₂[(roundPlane i j u).1, (roundPlane i j u).2, 0])] : Space) from
        funext (incl_holesBand h hj)]
    refine ContDiff.contMDiff (contDiff_piLp' 2 fun l => ?_)
    have h1 := contDiff_roundPlane (i := i) (j := j)
    have hq : ContDiff ℝ ∞ fun u : ℝ × ℝ =>
        (!₂[(roundPlane i j u).1, (roundPlane i j u).2, 0] : Space) := by
      refine contDiff_piLp' 2 fun l => ?_
      fin_cases l
      · simpa using h1.fst
      · simpa using h1.snd
      · simpa using contDiff_const
    fin_cases l
    · simpa using h1.fst
    · simpa using h1.snd
    · simpa using contDiff_iff_contDiffAt.2 fun u =>
        (((contDiff_profile g).comp hq).contDiffAt).sqrt (profile_roundPlane_pos h hj u).ne'
  refine ⟨hsm, fun x s => ?_, fun p q hpq => ?_, fun u => ?_⟩
  · simp [holesBand, roundPlane, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have e : roundPlane i j p = roundPlane i j q := by
      rw [← plane_holesBand h hj, hpq, plane_holesBand h hj]
    have hr : p.2 = q.2 := by
      refine strictMono_roundRadius.injective ((pow_left_inj₀ (roundRadius_mem h p.2).1.le
        (roundRadius_mem h q.2).1.le two_ne_zero).1 ?_)
      rw [← sqDist_roundPlane, e, sqDist_roundPlane]
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    simp only [roundPlane, hr, add_right_inj, neg_inj] at e₁ e₂
    have hne : roundRadius i j q.2 ≠ 0 := (roundRadius_mem h q.2).1.ne'
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hne e₁) (mul_left_cancel₀ hne e₂))
    exact ⟨hr, -m, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linear_combination -hm)⟩
  · have h' := mfderiv_comp u (contMDiff_plane.mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) (holesBand g i j u))
      (hsm.mdifferentiable (by simp) u)
    rw [hπ, mfderiv_eq_fderiv] at h'
    have hdet : Function.Injective (fderiv ℝ (roundPlane i j) u) :=
      ((LinearMap.isUnit_iff_isUnit_det _).2 (det_fderiv_roundPlane h u).ne'.isUnit |>
        (Module.End.isUnit_iff _).1).1
    have hi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (holesBand g i j) u) := fun v w hvw =>
      hdet ((congrArg (fun L => L v) h').trans
        ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) (holesBand g i j u)) hvw).trans
          (congrArg (fun L => L w) h').symm))
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (holesBand g i j) u
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hi⟩

/-- The band is positive. -/
theorem isOrientationPreserving_holesBand (h : i < j) (hj : j ≤ g) :
    IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g)
      (holesBand g i j) := by
  have hr : roundRadius i j 0 = middleRadius i j := by
    simp [roundRadius, ringRadius]
  obtain ⟨-, -, e2, e3⟩ := annulus_bounds (i := i) (j := j)
  have hp : roundPlane i j (0, 0) = (3 * (j : ℝ) + 3 / 2, 0) := by
    simp [roundPlane, hr, middleRadius]
    linarith
  refine isOrientationPreserving_of_plane (q := (0, 0)) (isAnnularBand_holesBand h hj) ?_ ?_ ?_
  · simp [incl_holesBand h hj, profile_roundPlane_pos h hj]
  · have hjR : (j : ℝ) ≤ g := by exact_mod_cast hj
    have hF : ∀ l, 1 / 2 < factor g l (incl (holesBand g i j (0, 0))) := fun l => by
      rw [incl_holesBand h hj, hp]
      rcases l with _ | l
      · simp [factor]
        nlinarith [j.cast_nonneg (α := ℝ)]
      · simp [factor]
        rcases Nat.lt_or_ge (l : ℕ) j with h' | h'
        · have : ((l : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h'
          nlinarith
        · have : (j : ℝ) ≤ (l : ℕ) := by exact_mod_cast h'
          nlinarith
    filter_upwards [eventually_all.2 fun l =>
        ((contDiff_factor g l).continuous.continuousAt).eventually
      (eventually_gt_nhds (hF l))] with a ha
    exact profile_eq_edge fun l => (ha l).le
  · rw [show plane ∘ holesBand g i j = roundPlane i j from funext (plane_holesBand h hj)]
    exact det_fderiv_roundPlane h _

/-- A point of the upper sheet over the open annulus of width one about the middle circle is on
the band. -/
theorem mem_range_holesBand (h : i < j) {p : Surface g} (hz : 0 < incl p 2)
    (h₁ : innerRadius i j ^ 2 ≤ sqDist i j (plane p))
    (h₂ : sqDist i j (plane p) ≤ outerRadius i j ^ 2) : p ∈ range (holesBand g i j) := by
  obtain ⟨h0, h0'⟩ := radius_lt h
  set a := (plane p).1 - centreBetween i j
  set b := (plane p).2
  set r := √(a ^ 2 + b ^ 2)
  have hr1 : innerRadius i j ≤ r := Real.le_sqrt_of_sq_le h₁
  have hr2 : r ≤ outerRadius i j := (Real.sqrt_le_left (h0.trans h0').le).2 h₂
  have hio : outerRadius i j - innerRadius i j = 1 / 2 := by
    simp [innerRadius, outerRadius]; ring
  obtain ⟨s, hs⟩ : ∃ s, roundRadius i j s = r := by
    refine ⟨Real.tan (Real.pi * (r - middleRadius i j)) / 2, ?_⟩
    have hπ := Real.pi_pos
    rw [roundRadius, ringRadius, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.arctan_tan
      (by simp only [middleRadius]; nlinarith) (by simp only [middleRadius]; nlinarith)]
    field_simp
    ring
  have hr0 : r ≠ 0 := (h0.trans_le hr1).ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, Circle.exp (2 * Real.pi * x) =
      ⟨⟨a / r, -b / r⟩, mem_sphere_zero_iff_norm.2 (by
        have h' : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
        rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
        field_simp
        exact h'.symm)⟩ := by
    refine ⟨Complex.arg ⟨a / r, -b / r⟩ / (2 * Real.pi), ?_⟩
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact Circle.exp_arg ⟨_, _⟩
  have hcs := congrArg (fun z : Circle => ((z : ℂ).re, (z : ℂ).im)) hx
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Prod.mk.injEq] at hcs
  refine ⟨(x, s), ?_⟩
  rw [holesBand, show roundPlane i j (x, s) = plane p from ?_]
  · exact lift_plane (by simp [sign, hz.le])
  simp only [roundPlane, hs, hcs.1, hcs.2]
  refine Prod.ext ?_ ?_
  · show centreBetween i j + r * (a / r) = (plane p).1
    rw [mul_div_cancel₀ _ hr0]
    exact add_sub_cancel _ _
  · show -(r * (-b / r)) = (plane p).2
    rw [mul_div_cancel₀ _ hr0, neg_neg]

/-- The turn of the planar twist at a height of the band, beyond that of the band. -/
def roundDefect (i j : ℕ) (n : ℤ) (s : ℝ) : ℝ :=
  n * Band.step s - n * Real.smoothTransition
    ((roundRadius i j s ^ 2 - innerRadius i j ^ 2) / (outerRadius i j ^ 2 - innerRadius i j ^ 2))

/-- It vanishes beyond the middle strip. -/
theorem roundDefect_eq_zero (h : i < j) (n : ℤ) {s : ℝ}
    (hs : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) : roundDefect i j n s = 0 := by
  obtain ⟨h0, h0'⟩ := radius_lt h
  have hd : 0 < outerRadius i j ^ 2 - innerRadius i j ^ 2 := by nlinarith
  obtain ⟨e1, e2⟩ := ringRadius_half
  have ho : roundRadius i j (1 / 2) = outerRadius i j := by
    simp only [roundRadius, e1, middleRadius, innerRadius, outerRadius]; ring
  have hi : roundRadius i j (-(1 / 2)) = innerRadius i j := by
    simp only [roundRadius, e2, middleRadius, innerRadius, outerRadius]; ring
  have hpos := (roundRadius_mem h s).1
  rcases lt_or_ge s (-(1 / 2)) with h1 | h1
  · have := (strictMono_roundRadius (i := i) (j := j)) h1
    rw [hi] at this
    rw [roundDefect, Band.step, Real.smoothTransition.zero_of_nonpos
        (le_sub_iff_add_le.1 (h1.le.trans (by norm_num))),
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (pow_le_pow_left₀ hpos.le this.le _)) hd.le)]
    simp
  · have h' : 1 / 2 < s := not_le.1 fun h' => hs ⟨h1, h'⟩
    have := (strictMono_roundRadius (i := i) (j := j)) h'
    rw [ho] at this
    rw [roundDefect, Band.step, Real.smoothTransition.one_of_one_le
        (sub_le_iff_le_add.1 (le_trans (by norm_num) h'.le)),
      Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by nlinarith))]
    simp

/-- The planar twist about holes is the twist along the band in the other sense, then a slide. -/
theorem twist_eq_slide_holesBand (h : i < j) (hj : j ≤ g) (n : ℤ) (p : Surface g) :
    twist g h hj n p =
      Band.slide (holesBand g i j) (roundDefect i j n) (Band.twist (holesBand g i j) (-n) p) := by
  have he := isAnnularBand_holesBand h hj
  show twistMap g i j n p = _
  by_cases hp : p ∈ range (holesBand g i j)
  · obtain ⟨u, rfl⟩ := hp
    rw [Band.twist_apply he, Band.slide_apply he]
    have hz : 0 < incl (holesBand g i j u) 2 := by
      simp [incl_holesBand h hj, profile_roundPlane_pos h hj u]
    rw [twistMap, if_pos hz, plane_holesBand h hj]
    show _ = lift g true _
    congr 1
    have hang : angle i j n (roundPlane i j u) =
        -(2 * Real.pi * (((-n : ℤ) : ℝ) * Band.step u.2 + roundDefect i j n u.2)) := by
      rw [angle, sqDist_roundPlane, roundDefect]; push_cast; ring
    simp only [turn, hang]
    simp only [Band.shear, roundPlane, Real.cos_neg, Real.sin_neg]
    rw [show 2 * Real.pi * (u.1 + ((-n : ℤ) : ℝ) * Band.step u.2 + roundDefect i j n u.2) =
        2 * Real.pi * u.1 +
          2 * Real.pi * (((-n : ℤ) : ℝ) * Band.step u.2 + roundDefect i j n u.2) by ring,
      Real.cos_add, Real.sin_add]
    ext <;> simp <;> ring
  · rw [Band.twist_of_notMem hp, Band.slide_of_notMem hp]
    refine twistMap_eq_self h n ?_
    by_contra hcon
    simp only [not_or, not_le] at hcon
    exact hp (mem_range_holesBand h hcon.1 hcon.2.1.le hcon.2.2.le)

/-- **The planar twist is a twist along the band.** An isotopy carries the twist along the band
by `-n` turns to the planar twist by `n` turns. -/
theorem exists_family_holesBand (h : i < j) (hj : j ≤ g) (n : ℤ) :
    ∃ G : I → Surface g ≃ₜ Surface g, Continuous (fun q : I × Surface g => G q.1 q.2) ∧
      G 0 = Homeomorph.refl _ ∧
      ∀ p, G 1 (Band.twist (holesBand g i j) (-n) p) = twist g h hj n p := by
  have he := isAnnularBand_holesBand h hj
  have hρ : ContDiff ℝ ∞ (roundDefect i j n) :=
    (contDiff_const.mul Band.contDiff_step).sub (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp
        ((((contDiff_const.add contDiff_ringRadius).pow 2).sub contDiff_const).div_const _)))
  have hfam := Band.contMDiff_slide_family he hρ fun s hs => roundDefect_eq_zero h n hs
  have hinv : ∀ (t : ℝ) (p : Surface g),
      Band.slide (holesBand g i j) (fun s => -t * roundDefect i j n s)
        (Band.slide (holesBand g i j) (fun s => t * roundDefect i j n s) p) = p := fun t p => by
    rw [Band.slide_slide he]
    have e : (fun s => t * roundDefect i j n s + -t * roundDefect i j n s) = fun _ => 0 :=
      funext fun s => by ring
    rw [e]
    exact Band.slide_zero he p
  have hc : ∀ t : ℝ, Continuous
      (Band.slide (holesBand g i j) fun s => t * roundDefect i j n s) := fun t => by
    have hcomp := hfam.continuous.comp (Continuous.prodMk_right t)
    exact hcomp
  let G : I → Surface g ≃ₜ Surface g := fun t =>
    { toFun := Band.slide (holesBand g i j) fun s => (t : ℝ) * roundDefect i j n s
      invFun := Band.slide (holesBand g i j) fun s => -(t : ℝ) * roundDefect i j n s
      left_inv := hinv t
      right_inv := fun p => by
        have := hinv (-(t : ℝ)) p
        rwa [neg_neg] at this
      continuous_toFun := hc _
      continuous_invFun := hc _ }
  refine ⟨G, ?_, Homeomorph.ext fun p => ?_, fun p => ?_⟩
  · exact Continuous.comp hfam.continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · show Band.slide (holesBand g i j) (fun s => ((0 : I) : ℝ) * roundDefect i j n s) p = p
    simp only [Icc.coe_zero, zero_mul]
    exact Band.slide_zero he p
  · show Band.slide (holesBand g i j) (fun s => ((1 : I) : ℝ) * roundDefect i j n s) _ = _
    simp only [Icc.coe_one, one_mul]
    exact (twist_eq_slide_holesBand h hj n p).symm

end Canon.StandardSurface

end
