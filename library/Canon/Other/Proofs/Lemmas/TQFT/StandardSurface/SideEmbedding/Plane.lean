import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideEmbedding.RadialPush

/-!
# The planar region of a surface on one side of the chord of the next surface

The radial push followed by a squeeze of the abscissae left of `113 / 25` carries the disc with `g`
holes, without the point furthest to the left, onto the part right of the chord over `9 / 2` of the
disc with `g + 1` holes. It moves the planar profile by a smooth positive ratio.

## Main definitions

* `Canon.StandardSurface.squeezeLeft`: the squeeze of the abscissae;
* `Canon.StandardSurface.sidePlane`: the planar map;
* `Canon.StandardSurface.sideStretch`: the ratio of the profiles.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Canon.StandardSurface

open HandlebodyProfile

variable {g : ℕ}

/-- The line that the squeeze follows on the left. -/
def leftLine (g : ℕ) (x : ℝ) : ℝ := 9 / 2 + (x + (3 * g + 5)) / (500 * (3 * g + 5))

/-- The squeeze of the abscissae right of `-(3 g + 5)` onto those right of `9 / 2`. -/
def squeezeLeft (g : ℕ) (x : ℝ) : ℝ :=
  leftLine g x + Real.smoothTransition ((x - 901 / 200) / (1 / 100)) * (x - leftLine g x)

/-- The factor by which the squeeze stretches the ordinates. -/
def squeezeScale (g : ℕ) (x : ℝ) : ℝ :=
  if 113 / 25 ≤ x then 1 else rim (g + 1) (squeezeLeft g x) / rim (g + 1) x

/-- The planar map. -/
def sidePlane (g : ℕ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (squeezeLeft g (radialPush g w).1, squeezeScale g (radialPush g w).1 * (radialPush g w).2)

/-- The ratio of the factors of the rims. -/
def sideRatio (g : ℕ) (w : ℝ × ℝ) : ℝ :=
  squeezeScale g (radialPush g w).1 ^ 2 * radialRatio g w

/-- The ratio of the profiles. -/
def sideStretch (g : ℕ) (w : ℝ × ℝ) : ℝ :=
  collarRatio (rimFactor (g + 1) (sidePlane g w)) * sideRatio g w / collarRatio (rimFactor g w)

/-- The abscissae to which the squeeze applies. -/
def sideDomain (g : ℕ) : Set (ℝ × ℝ) := {w | -(3 * (g : ℝ) + 5) < (radialPush g w).1}

/-- On the left the line stays short of the step. -/
theorem leftLine_mem {x : ℝ} (h₁ : -(3 * (g : ℝ) + 5) < x) (h₂ : x ≤ 113 / 25) :
    9 / 2 < leftLine g x ∧ leftLine g x ≤ 2252 / 500 := by
  have hg : (5 : ℝ) ≤ 3 * g + 5 := by linarith [Nat.cast_nonneg (α := ℝ) g]
  have h3 : (x + (3 * g + 5)) / (500 * (3 * g + 5)) ≤ 2 / 500 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : 0 < (x + (3 * g + 5)) / (500 * (3 * (g : ℝ) + 5)) :=
    div_pos (by linarith) (by positivity)
  constructor <;> simp only [leftLine] <;> linarith

/-- Right of `903 / 200` nothing is squeezed. -/
theorem squeezeLeft_eq_self {x : ℝ} (h : 903 / 200 ≤ x) : squeezeLeft g x = x := by
  rw [squeezeLeft, Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).2 (by linarith))]
  ring

/-- The squeeze is smooth. -/
theorem contDiff_squeezeLeft (g : ℕ) : ContDiff ℝ ∞ (squeezeLeft g) := by
  have h : ContDiff ℝ ∞ (leftLine g) := by unfold leftLine; fun_prop
  exact h.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (contDiff_id.sub h))

/-- The squeeze maps into the abscissae right of the chord, and left of `113 / 25` those left of
it. -/
theorem squeezeLeft_mem {x : ℝ} (h : -(3 * (g : ℝ) + 5) < x) :
    9 / 2 < squeezeLeft g x ∧ (x ≤ 113 / 25 → squeezeLeft g x ≤ 113 / 25) := by
  rcases le_total (903 / 200) x with hx | hx
  · rw [squeezeLeft_eq_self hx]
    exact ⟨by linarith, fun h' => h'⟩
  · obtain ⟨h1, h2⟩ := leftLine_mem h (by linarith)
    set σ := Real.smoothTransition ((x - 901 / 200) / (1 / 100)) with hσ
    have hσ0 := Real.smoothTransition.nonneg ((x - 901 / 200) / (1 / 100))
    have hσ1 := Real.smoothTransition.le_one ((x - 901 / 200) / (1 / 100))
    rw [squeezeLeft, ← hσ]
    rcases le_total x (901 / 200) with h3 | h3
    · have : σ = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
      rw [this]
      exact ⟨by linarith, fun _ => by linarith⟩
    · exact ⟨by nlinarith, fun _ => by nlinarith⟩

/-- The squeeze increases. -/
theorem deriv_squeezeLeft_pos {x : ℝ} (h : -(3 * (g : ℝ) + 5) < x) :
    0 < deriv (squeezeLeft g) x := by
  set a : ℝ := 1 / (500 * (3 * g + 5))
  have ha : 0 < a ∧ a ≤ 1 / 2 := by
    have hg : (5 : ℝ) ≤ 3 * g + 5 := by linarith [Nat.cast_nonneg (α := ℝ) g]
    exact ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith)⟩
  set s : ℝ → ℝ := fun y => Real.smoothTransition ((y - 901 / 200) / (1 / 100)) with hs
  have hsd : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hmono : Monotone s := fun u v huv => Real.smoothTransition.monotone (by gcongr)
  have hl : HasDerivAt (leftLine g) a x := by
    show HasDerivAt (fun y : ℝ => 9 / 2 + (y + (3 * (g : ℝ) + 5)) / (500 * (3 * g + 5))) _ x
    exact (((hasDerivAt_id x).add_const (3 * (g : ℝ) + 5)).div_const _).const_add (9 / 2 : ℝ)
  have hd : HasDerivAt (squeezeLeft g)
      (a + (deriv s x * (x - leftLine g x) + s x * (1 - a))) x :=
    hl.add (((hsd.differentiable (by simp)) x).hasDerivAt.mul ((hasDerivAt_id x).sub hl))
  rw [hd.deriv]
  have h0 : 0 ≤ s x := Real.smoothTransition.nonneg _
  have h1 : s x ≤ 1 := Real.smoothTransition.le_one _
  have key : 0 ≤ deriv s x * (x - leftLine g x) := by
    rcases lt_or_ge x (901 / 200) with hx | hx
    · rw [(show s =ᶠ[𝓝 x] fun _ => (0 : ℝ) from (eventually_lt_nhds hx).mono fun y hy =>
        Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))).deriv_eq]
      simp
    · refine mul_nonneg hmono.deriv_nonneg (sub_nonneg.2 ?_)
      rcases le_total x (113 / 25) with hx' | hx'
      · linarith [(leftLine_mem h hx').2]
      · simp only [leftLine]
        have : (x + (3 * g + 5)) / (500 * (3 * (g : ℝ) + 5)) ≤ x - 9 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) g]
        linarith
  nlinarith

/-- Every abscissa right of the chord is reached. -/
theorem exists_squeezeLeft_eq {u : ℝ} (hu : 9 / 2 < u) :
    ∃ x, -(3 * (g : ℝ) + 5) < x ∧ squeezeLeft g x = u := by
  rcases le_total (903 / 200) u with h | h
  · exact ⟨u, by linarith [Nat.cast_nonneg (α := ℝ) g], squeezeLeft_eq_self h⟩
  · obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (a := -(3 * (g : ℝ) + 5)) (b := 903 / 200)
      (by linarith [Nat.cast_nonneg (α := ℝ) g]) (contDiff_squeezeLeft g).continuous.continuousOn
      (show u ∈ Icc (squeezeLeft g (-(3 * (g : ℝ) + 5))) (squeezeLeft g (903 / 200)) from by
        refine ⟨?_, by rwa [squeezeLeft_eq_self le_rfl]⟩
        rw [squeezeLeft, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by linarith [Nat.cast_nonneg (α := ℝ) g]) (by norm_num)), zero_mul, add_zero]
        simp [leftLine]
        linarith)
    refine ⟨x, lt_of_le_of_ne hx.1 fun e => ?_, hxe⟩
    rw [← e, squeezeLeft, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith [Nat.cast_nonneg (α := ℝ) g]) (by norm_num)), zero_mul, add_zero] at hxe
    simp [leftLine] at hxe
    linarith

/-- The squeeze is injective. -/
theorem strictMonoOn_squeezeLeft (g : ℕ) :
    StrictMonoOn (squeezeLeft g) (Ioi (-(3 * (g : ℝ) + 5))) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) (contDiff_squeezeLeft g).continuous.continuousOn
    fun x hx => deriv_squeezeLeft_pos (by simpa using hx)

/-- The stretch of the ordinates is positive, and moves the factor of the rim by its square. -/
theorem squeezeScale_spec {x : ℝ} (h : -(3 * (g : ℝ) + 5) < x) (y : ℝ) :
    0 < squeezeScale g x ∧ rimFactor (g + 1) (squeezeLeft g x, squeezeScale g x * y) =
      squeezeScale g x ^ 2 * rimFactor (g + 1) (x, y) := by
  unfold squeezeScale
  split_ifs with hx
  · rw [squeezeLeft_eq_self (by linarith)]
    simp
  · rw [not_le] at hx
    have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    obtain ⟨h1, h2⟩ := squeezeLeft_mem h
    have ha : 0 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 - x ^ 2 := by push_cast; nlinarith
    have hb : 0 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 - squeezeLeft g x ^ 2 := by
      push_cast; nlinarith [h2 hx.le]
    refine ⟨div_pos (Real.sqrt_pos.2 hb) (Real.sqrt_pos.2 ha), ?_⟩
    simp only [rimFactor, rim, mul_pow, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    field_simp
    ring

/-- The stretch of the ordinates is smooth. -/
theorem contDiffAt_squeezeScale {x : ℝ} (h : -(3 * (g : ℝ) + 5) < x) :
    ContDiffAt ℝ ∞ (squeezeScale g) x := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rcases lt_or_ge (903 / 200) x with hx | hx
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hx] with y hy
    unfold squeezeScale
    split_ifs with h'
    · rfl
    · rw [squeezeLeft_eq_self hy.le, rim, div_self (Real.sqrt_pos.2 ?_).ne']
      push_cast
      nlinarith [not_le.1 h']
  · have ha : 0 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 - x ^ 2 := by push_cast; nlinarith
    have hb : 0 < (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2 - squeezeLeft g x ^ 2 := by
      push_cast; nlinarith [(squeezeLeft_mem h).1, (squeezeLeft_mem h).2 (by linarith)]
    refine ((((contDiffAt_const (c := (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2)).sub
      ((contDiff_squeezeLeft g).contDiffAt.pow 2)).sqrt hb.ne').div
      (((contDiffAt_const (c := (3 * ((g + 1 : ℕ) : ℝ) + 2) ^ 2)).sub
        (contDiffAt_id.pow 2)).sqrt ha.ne') (Real.sqrt_pos.2 ha).ne').congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (show x < 113 / 25 by linarith)] with y hy
    exact if_neg (not_le.2 hy)

/-- The ratio of the rims is positive. -/
theorem radialRatio_pos (hg : 0 < g) (w : ℝ × ℝ) : 0 < radialRatio g w := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  set v := fromCentre w with hv
  set a := rayRoot (3 * g + 2) 3 v with ha
  set b := rayRoot (3 * g + 5) 6 v with hb
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = (3 * (g : ℝ) + 2) ^ 2 - 3 ^ 2 * (v.2 / planeLength v) ^ 2 :=
    Real.sq_sqrt (rayRoot_pos (by norm_num) (by linarith) v).le
  have hb2 : b ^ 2 = (3 * (g : ℝ) + 5) ^ 2 - 6 ^ 2 * (v.2 / planeLength v) ^ 2 :=
    Real.sq_sqrt (rayRoot_pos (by norm_num) (by linarith) v).le
  rcases le_or_gt (rimFactor g w) 0 with hf | hf
  · have h := le_planeLength_of_rimFactor_nonpos hf
    obtain ⟨hden, -⟩ := rimFactor_radialPush hg (w := w) (by linarith)
    rw [radialRatio_eq hg (by linarith)]
    have hs : (v.2 / planeLength v) ^ 2 ≤ 1 := by
      nlinarith [direction_spec (v := v) (by linarith), sq_nonneg (v.1 / planeLength v)]
    have hab : a ≤ b := le_of_pow_le_pow_left₀ two_ne_zero hb0 (by rw [ha2, hb2]; nlinarith)
    have := sub_nonneg.2 hab
    positivity
  · unfold radialRatio
    rw [if_neg hf.ne']
    refine div_pos ?_ hf
    rcases (planeLength_nonneg v).eq_or_lt with h0 | h0
    · rw [radialPush_of_le (by linarith)]
      have := sq_planeLength v
      rw [← h0] at this
      simp only [hv, fromCentre] at this
      have h1 : w.1 = 3 := by nlinarith
      have h2 : w.2 = 0 := by nlinarith
      simp only [rimFactor, h1, h2]
      push_cast
      nlinarith
    · set r := planeLength v
      set c := v.1 / r with hc
      set s := v.2 / r with hs
      have hcs : c ^ 2 + s ^ 2 = 1 := direction_spec h0
      have h1 : w.1 = 3 + r * c := by
        rw [hc, show v.1 = w.1 - 3 from rfl]; field_simp; ring
      have h2 : w.2 = r * s := by rw [hs, show v.2 = w.2 from rfl]; field_simp
      have ha3 : 3 * |c| < a := by
        refine lt_of_pow_lt_pow_left₀ 2 ha0 ?_
        rw [mul_pow, sq_abs, ha2]; nlinarith
      have hb3 : 6 * |c| < b := by
        refine lt_of_pow_lt_pow_left₀ 2 hb0 ?_
        rw [mul_pow, sq_abs, hb2]; nlinarith
      have e1 : rimFactor g w = (a - 3 * c - r) * (r + 3 * c + a) := by
        simp only [rimFactor, h1, h2]
        linear_combination -ha2 + (9 - r ^ 2) * hcs
      have hr : r < a - 3 * c := by
        by_contra hcon
        rw [e1] at hf
        nlinarith [neg_abs_le c]
      set r' := r + pushStep g r * rayGain g v
      have hgain := rayGain_nonneg hg h0
      have hr' : r ≤ r' := le_add_of_nonneg_right (mul_nonneg (pushStep_mem g r).1 hgain)
      have hr'' : r' ≤ r + (b - a - 3 * c) := by
        have : rayGain g v = b - a - 3 * c := rfl
        nlinarith [(pushStep_mem g r).2]
      have hp : radialPush g w = (6 + r' * c, r' * s) := by
        have e : pushScale g v = r' / r := by
          rw [pushScale, add_div, div_self h0.ne']
        rw [radialPush, e, hc, hs]
        exact Prod.ext (by simp only [v, fromCentre]; field_simp)
          (by simp only [v, fromCentre]; field_simp)
      have e2 : rimFactor (g + 1) (radialPush g w) = (b - (r' + 6 * c)) * (b + (r' + 6 * c)) := by
        simp only [rimFactor, hp]
        push_cast
        linear_combination -hb2 + (36 - r' ^ 2) * hcs
      rw [e2]
      exact mul_pos (by linarith) (by linarith [neg_abs_le c, le_abs_self c])

/-- The ratio of the factors of the rims moves them. -/
theorem sideRatio_mul (hg : 0 < g) {w : ℝ × ℝ} (hw : w ∈ sideDomain g) :
    0 < sideRatio g w ∧ rimFactor (g + 1) (sidePlane g w) = sideRatio g w * rimFactor g w := by
  obtain ⟨h, he⟩ := squeezeScale_spec (y := (radialPush g w).2) hw
  refine ⟨mul_pos (pow_pos h 2) (radialRatio_pos hg w), ?_⟩
  rw [sideRatio, mul_assoc, radialRatio_mul hg]
  exact he

/-- Off the rim and right of the chord a hole of the next surface is that of the surface, moved
by `3`; elsewhere neither bends the profile. -/
theorem bump_factor_sidePlane (hg : 0 < g) {w : ℝ × ℝ} (hw : w ∈ sideDomain g) (k : Fin g) :
    bump (1 - 2 * factor (g + 1) (some k.succ) !₂[(sidePlane g w).1, (sidePlane g w).2, 0]) =
      bump (1 - 2 * factor g (some k) !₂[w.1, w.2, 0]) := by
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hk1 : ((k : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast k.2
  set r := planeLength (fromCentre w)
  set p := pushScale g (fromCentre w) with hpdef
  have hp : 1 ≤ p := one_le_pushScale hg (fromCentre w)
  have hr0 : 0 ≤ r := planeLength_nonneg _
  have hv : (w.1 - 3) ^ 2 + w.2 ^ 2 = r ^ 2 := (sq_planeLength (fromCentre w)).symm
  have hleft : (radialPush g w).1 ≤ 113 / 25 →
      bump (1 - 2 * factor (g + 1) (some k.succ) !₂[(sidePlane g w).1, (sidePlane g w).2, 0]) = 0 :=
    fun hx => bump_of_nonpos (by
      have hβ := (squeezeLeft_mem hw).2 hx
      simp [factor, sidePlane]
      nlinarith [sq_nonneg (squeezeScale g (radialPush g w).1 * (radialPush g w).2)])
  have hplane : 113 / 25 < (radialPush g w).1 → sidePlane g w = radialPush g w := fun hx => by
    simp [sidePlane, squeezeLeft_eq_self (g := g) (x := (radialPush g w).1) (by linarith),
      squeezeScale, hx.le]
  by_cases hr : r ≤ 3 * g - 3 / 2
  · have hG := radialPush_of_le hr
    by_cases hx : (radialPush g w).1 ≤ 113 / 25
    · rw [hleft hx, bump_of_nonpos]
      rw [hG] at hx
      simp [factor]
      nlinarith [sq_nonneg w.2]
    · rw [hplane (not_le.1 hx), hG]
      congr 1
      simp [factor]
      ring
  · rw [not_le] at hr
    have h1 : w.1 - 3 ≤ r := by nlinarith
    have hrk : 3 / 2 ≤ r - 3 * (k : ℕ) := by linarith
    have e1 : (r - 3 * (k : ℕ)) ^ 2 ≤ (w.1 - 3 * ((k : ℕ) + 1)) ^ 2 + w.2 ^ 2 := by nlinarith
    rw [bump_of_nonpos (t := 1 - 2 * factor g (some k) _) (by simp [factor]; nlinarith)]
    by_cases hx : (radialPush g w).1 ≤ 113 / 25
    · exact hleft hx
    · rw [hplane (not_le.1 hx)]
      have hpr : 3 / 2 ≤ p * r - 3 * (k : ℕ) := by nlinarith
      have e2 : (p * r - 3 * (k : ℕ)) ^ 2 ≤
          (6 + p * (w.1 - 3) - 3 * (((k : ℕ) + 1 : ℝ) + 1)) ^ 2 + (p * w.2) ^ 2 := by
        have e : (6 + p * (w.1 - 3) - 3 * (((k : ℕ) + 1 : ℝ) + 1)) ^ 2 + (p * w.2) ^ 2 =
            p ^ 2 * r ^ 2 - 6 * (k : ℕ) * (p * (w.1 - 3)) + 9 * ((k : ℕ) : ℝ) ^ 2 := by
          linear_combination p ^ 2 * hv
        nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (k : ℕ) * p by positivity)]
      refine bump_of_nonpos ?_
      simp [factor, radialPush, ← hpdef]
      nlinarith

/-- The profile moves by the ratio. -/
theorem profile_sidePlane (hg : 0 < g) {w : ℝ × ℝ} (hw : w ∈ sideDomain g) :
    0 < sideStretch g w ∧
      profile (g + 1) !₂[(sidePlane g w).1, (sidePlane g w).2, 0] =
        sideStretch g w * profile g !₂[w.1, w.2, 0] := by
  obtain ⟨hK, hKpos, hKmul⟩ := collarRatio_spec
  obtain ⟨hρ, hf⟩ := sideRatio_mul hg hw
  have hμ : 0 < sideStretch g w := div_pos (mul_pos (hKpos _) hρ) (hKpos _)
  refine ⟨hμ, ?_⟩
  set f := rimFactor g w
  set f' := rimFactor (g + 1) (sidePlane g w)
  have e0 : factor (g + 1) (some 0) !₂[(sidePlane g w).1, (sidePlane g w).2, 0] ≥ 1 / 2 := by
    have h := (squeezeLeft_mem (g := g) hw).1
    simp [factor, sidePlane]
    nlinarith [sq_nonneg (squeezeScale g (radialPush g w).1 * (radialPush g w).2)]
  have hscale : (edge - bump (1 - 2 * f')) = sideStretch g w * (edge - bump (1 - 2 * f)) := by
    rw [← hKmul, ← hKmul]
    show collarRatio f' * f' = collarRatio f' * sideRatio g w / collarRatio f * (collarRatio f * f)
    rw [hf]
    field_simp [(hKpos f).ne']
  set H := ∑ k : Fin g, bump (1 - 2 * factor g (some k) !₂[w.1, w.2, 0]) with hH
  have h1 : profile g !₂[w.1, w.2, 0] = edge - bump (1 - 2 * f) - H := by
    rw [profile, Fintype.sum_option, ← hH, sub_sub]
    simp [factor, f, rimFactor]
  have h2 : profile (g + 1) !₂[(sidePlane g w).1, (sidePlane g w).2, 0] =
      edge - bump (1 - 2 * f') - H := by
    rw [profile, Fintype.sum_option, Fin.sum_univ_succ,
      bump_of_nonpos (t := 1 - 2 * factor (g + 1) (some 0) _) (by linarith), zero_add,
      Finset.sum_congr rfl fun k _ => bump_factor_sidePlane hg hw k, ← hH, sub_sub]
    simp [factor, f', rimFactor]
  rw [h1, h2, hscale]
  by_cases hHz : H = 0
  · rw [hHz]; ring
  · obtain ⟨k, hk⟩ : ∃ k : Fin g, bump (1 - 2 * factor g (some k) !₂[w.1, w.2, 0]) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hHz (Finset.sum_eq_zero fun k _ => hcon k)
    have hlt : ∀ {n : ℕ} {i : Option (Fin n)} {q},
        bump (1 - 2 * factor n i q) ≠ 0 → factor n i q < 1 / 2 := fun {n i q} h => by
      by_contra hcon
      exact h (bump_of_nonpos (by linarith [not_lt.1 hcon]))
    have hf1 : 1 / 2 ≤ f := by
      simpa [factor, f, rimFactor] using half_le_factor (l := none) (hlt hk) (by simp)
    have hf2 : 1 / 2 ≤ f' := by
      refine (half_le_factor (l := none) (hlt (bump_factor_sidePlane hg hw k ▸ hk))
        (by simp)).trans_eq ?_
      simp [factor, f', rimFactor]
    rw [bump_of_nonpos (t := 1 - 2 * f) (by linarith), bump_of_nonpos (t := 1 - 2 * f')
        (by linarith),
      sub_zero] at hscale
    have : sideStretch g w = 1 := by nlinarith [edge_pos]
    rw [this]
    ring

/-- The planar map and the ratio are smooth. -/
theorem contDiffAt_sidePlane (hg : 0 < g) {w : ℝ × ℝ} (hw : w ∈ sideDomain g) :
    ContDiffAt ℝ ∞ (sidePlane g) w ∧ ContDiffAt ℝ ∞ (sideStretch g) w := by
  have hG := (contDiff_radialPush hg).contDiffAt (x := w)
  have hβ := (contDiff_squeezeLeft g).contDiffAt.comp w hG.fst
  have hσ := (contDiffAt_squeezeScale hw).comp w hG.fst
  have hP : ContDiffAt ℝ ∞ (sidePlane g) w := hβ.prodMk (hσ.mul hG.snd)
  have hf : ∀ k, ContDiff ℝ ∞ (rimFactor k) := fun k => by unfold rimFactor; fun_prop
  refine ⟨hP, ((collarRatio_spec.1.contDiffAt.comp w ((hf _).contDiffAt.comp w hP)).mul
    ((hσ.pow 2).mul (contDiff_radialRatio hg).contDiffAt)).div
    (collarRatio_spec.1.contDiffAt.comp w (hf g).contDiffAt) ?_⟩
  exact (collarRatio_spec.2.1 _).ne'

/-- The planar map is injective. -/
theorem injOn_sidePlane (hg : 0 < g) : InjOn (sidePlane g) (sideDomain g) := by
  intro w hw w' hw' e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  have h1 : (radialPush g w).1 = (radialPush g w').1 :=
    (strictMonoOn_squeezeLeft g).injOn hw hw' e1
  refine radialPush_injective hg (Prod.ext h1 ?_)
  have e2' : squeezeScale g (radialPush g w).1 * (radialPush g w).2 =
      squeezeScale g (radialPush g w').1 * (radialPush g w').2 := e2
  rw [← h1] at e2'
  exact mul_left_cancel₀ (squeezeScale_spec (g := g) hw 0).1.ne' e2'

/-- The planar map reaches every point right of the chord. -/
theorem exists_sidePlane_eq (hg : 0 < g) {u : ℝ × ℝ} (hu : 9 / 2 < u.1) :
    ∃ w ∈ sideDomain g, sidePlane g w = u := by
  obtain ⟨x, hx, hxu⟩ := exists_squeezeLeft_eq (g := g) hu
  have hs := (squeezeScale_spec (g := g) hx 0).1
  obtain ⟨w, hw⟩ := radialPush_surjective hg (x, u.2 / squeezeScale g x)
  refine ⟨w, by simpa [sideDomain, hw] using hx, ?_⟩
  simp [sidePlane, hw, hxu, mul_div_cancel₀ _ hs.ne']

/-- The differential of the planar map is injective. -/
theorem injective_fderiv_sidePlane (hg : 0 < g) {w : ℝ × ℝ} (hw : w ∈ sideDomain g) :
    Function.Injective (fderiv ℝ (sidePlane g) w) := by
  set u := radialPush g w with hu
  have hG := ((contDiff_radialPush hg).differentiable (by simp) w).hasFDerivAt
  have hB := ((contDiff_squeezeLeft g).differentiable (by simp) u.1).hasDerivAt.comp_hasFDerivAt u
    (hasFDerivAt_fst (𝕜 := ℝ) (p := u))
  have hS := (((contDiffAt_squeezeScale hw).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt
    u (hasFDerivAt_fst (𝕜 := ℝ) (p := u))).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := u))
  have hd := (hB.prodMk hS).comp w hG
  rw [show fderiv ℝ (sidePlane g) w = _ from hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨z1, z2⟩ := Prod.ext_iff.1 hz
  simp at z1 z2
  have h1 := z1.resolve_left (deriv_squeezeLeft_pos hw).ne'
  rw [h1] at z2
  simp at z2
  exact (injective_iff_map_eq_zero _).1 (injective_fderiv_radialPush hg w) z
    (Prod.ext h1 (z2.resolve_left (squeezeScale_spec (g := g) hw 0).1.ne'))

end Canon.StandardSurface

end
