/-
Tests for the five framed knots over the twice-punctured disc.
-/
import Canon.Skein.TwicePuncturedDisc.Loops
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Skein.TwicePuncturedDisc
import Canon.Lemmas.Skein.TwicePuncturedDisc.EightResolution
import Canon.Lemmas.Skein.TwicePuncturedDiscAlgebra
import Canon.Lemmas.Skein.TwicePuncturedDiscSpace
import Canon.Lemmas.Skein.VerticalBandFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Tests for the loops over the twice-punctured disc

For each of the five bands: it never takes the default value of `toDisc`, it has period `1`, its
values at some parameters, the set of points of the disc under it, and the fact that it is a
family of bands, hence a framed knot.  For the round loops: where they meet the horizontal axis,
which shows the holes that they go around, and the half-turn of the disc exchanging the first
two.  For the figure-eight knots: the double point, the velocities of the two branches there and
which of them is the upper one, the sign of every crossing of the diagram (positive for `γ`,
negative for `γ̄`), the side of the vertical axis on which each lobe lies, where the lobes cross
the horizontal axis, and the symmetries relating the knots.

In the skein algebra of the twice-punctured disc: a polynomial threaded along a round loop is the
polynomial of the class of its circle, the three round loops commute, and the automorphism
induced by the half-turn of the disc exchanges the loops around the two holes and fixes the loop
around both holes and the two figure-eight knots.  The mirror map, induced by the reflection in
the plane of height `0`, goes from the skein algebra with parameter `A` to the one with parameter
`A⁻¹`; it fixes the round loops and exchanges the two figure-eight knots, so that each of the two
formulas for Chebyshev-threaded curves is the mirror image of the other.

In Euclidean 3-space, which contains the thickened disc: the knot with the vertical framing
over the figure-eight curve at the heights `ε cos 2πt`, `ε = ±1`, has framing `ε`, the writhe of
its diagram; the bands of the round loops are untwisted, the band of `γ` has framing `+1` and the
band of `γ̄` framing `-1`.  For `A ^ 12 = 1`
the linking functional of `ℝ³` therefore takes the values `-A² - A⁻²` on `x₁`, `x₂` and `y`, its
square on `x₁ x₂`, and `(-A² - A⁻²) (-A³)` and `(-A² - A⁻²) (-A⁻³)` on `γ` and `γ̄`; hence the
two formulas for `N = 1` fail with `γ` and `γ̄` exchanged when `A² = -1`, and there the classes of
`γ` and `γ̄` differ.  In the skein algebra of the disc itself, at every parameter, the resolution
of the double point gives `γ = A⁻¹ y + A x₁ x₂` and `γ̄ = A y + A⁻¹ x₁ x₂`: the lobes of the
figure eight go around the two holes and the crossings are those of the two formulas.
-/

namespace Skein.TwicePuncturedDisc.LoopsSanity

open Real Set TopologicalSpace
open scoped Manifold ContDiff

/-! ### The map `toDisc` and bands over plane curves -/

/-- The map `toDisc` is injective on the interior of the twice-punctured disc. -/
theorem toDisc_inj {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Opens.interior twicePuncturedDisc)
    (hq : q ∈ Opens.interior twicePuncturedDisc) (h : toDisc p = toDisc q) : p = q := by
  rw [← coe_toDisc hp, ← coe_toDisc hq, h]

/-- The default value of `toDisc` is the centre of the disc: the centre `(2, 0)` of the second
hole, which is not a point of the twice-punctured disc, is sent there. -/
theorem coe_toDisc_hole : (toDisc !₂[2, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
  have h : (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) ∉ Opens.interior twicePuncturedDisc := by
    intro h
    have h1 : 1 ≤ dist (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] :=
      (interior_subset h : _ ∈ twicePuncturedDisc).2.2
    rw [dist_self] at h1
    norm_num at h1
  simp [toDisc, h]

/-- The vertically framed knot over a smooth closed plane curve of period `1` that stays in the
interior of the twice-punctured disc and has nowhere vanishing velocity, with a smooth height of
period `1`, is a family of bands, hence a framed knot, as soon as two parameters with the same
point of the curve differ by an integer or have heights more than `1 / 2` apart: the projection
of the knot may be an immersed curve with double points. -/
theorem isBandFamily_of_planeCurve {c c' : ℝ → EuclideanSpace ℝ (Fin 2)} {h : ℝ → ℝ}
    (hmem : ∀ t, c t ∈ Opens.interior twicePuncturedDisc) (hc : ContDiff ℝ ∞ c)
    (hh : ContDiff ℝ ∞ h) (hcp : Function.Periodic c 1) (hhp : Function.Periodic h 1)
    (hd : ∀ t, HasDerivAt c (c' t) t) (hne : ∀ t, c' t ≠ 0)
    (hsep : ∀ t t', c t = c t' → (∃ k : ℤ, t' = t + k) ∨ 1 / 2 < |h t - h t'|) :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand (fun t => toDisc (c t)) h (1 / 4) := by
  have e : (fun t => (toDisc (c t) : EuclideanSpace ℝ (Fin 2))) = c :=
    funext fun t => coe_toDisc (hmem t)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun t => toDisc (c t) :=
    contMDiff_of_contDiff_coe (by rw [e]; exact hc)
  refine isBandFamily_verticalBand (γ := fun _ t => toDisc (c t)) (h := fun _ => h)
    (r := fun _ => 1 / 4) (fun _ => by norm_num) (fun _ => hγ) (fun _ => hh)
    (fun _ t => congrArg toDisc (hcp t)) (fun _ => hhp) (fun _ t => ?_) (fun i j t t' heq => ?_)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
  · exact mfderiv_ne_zero_of_hasDerivAt_coe (hγ.mdifferentiableAt (by simp))
      (by rw [e]; exact hd t) (hne t)
  · rcases hsep t t' (toDisc_inj (hmem t) (hmem t') heq) with hk | hlt
    · exact Or.inl ⟨Subsingleton.elim i j, hk⟩
    · exact Or.inr (by linarith)

/-! ### The vertical framing -/

/-- The knot is the curve `s = 0` of its band: the point of parameter `t` lies over `γ t` at the
height `h t`. -/
theorem verticalKnot_zero (γ : ℝ → Opens.interior twicePuncturedDisc) (h : ℝ → ℝ) (t : ℝ) :
    verticalBand γ h (1 / 4) (t, 0) = (γ t, h t) := by
  simp [verticalBand]

/-- The framing is parallel to the `ℝ` factor: all points of the band with the parameter `t` lie
over the point `γ t` of the disc. -/
theorem verticalKnot_fst (γ : ℝ → Opens.interior twicePuncturedDisc) (h : ℝ → ℝ) (t s : ℝ) :
    (verticalBand γ h (1 / 4) (t, s)).1 = γ t :=
  rfl

/-- The framing points upwards: across the band the height increases strictly. -/
theorem verticalKnot_snd_lt (γ : ℝ → Opens.interior twicePuncturedDisc) (h : ℝ → ℝ) (t : ℝ)
    {s s' : ℝ} (hs : s < s') : (verticalBand γ h (1 / 4) (t, s)).2 <
      (verticalBand γ h (1 / 4) (t, s')).2 := by
  simp only [verticalBand]
  linarith

/-- The framing vector: across the band the height grows at the constant rate `1 / 4`, while the
point of the disc under the band does not move. -/
theorem hasDerivAt_verticalKnot_snd (γ : ℝ → Opens.interior twicePuncturedDisc) (h : ℝ → ℝ)
    (t s : ℝ) : HasDerivAt (fun s => (verticalBand γ h (1 / 4) (t, s)).2) (1 / 4) s := by
  simp only [verticalBand]
  simpa using ((hasDerivAt_id s).const_mul (1 / 4 : ℝ)).const_add (h t)

/-- The cross-section of the band over one point of the knot is the vertical segment of
half-length `1 / 4` about that point. -/
theorem image_verticalKnot_Icc (γ : ℝ → Opens.interior twicePuncturedDisc) (h : ℝ → ℝ) (t : ℝ) :
    (fun s => verticalBand γ h (1 / 4) (t, s)) '' Icc (-1) 1 =
      {γ t} ×ˢ Icc (h t - 1 / 4) (h t + 1 / 4) := by
  ext q
  simp only [verticalBand, mem_image, mem_Icc, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨rfl, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨4 * (q.2 - h t), ⟨by linarith, by linarith⟩, Prod.ext h1.symm ?_⟩
    show h t + 1 / 4 * (4 * (q.2 - h t)) = q.2
    ring

/-- A knot with the vertical framing has the period of its curve and of its height. -/
theorem verticalKnot_add_one {γ : ℝ → Opens.interior twicePuncturedDisc} {h : ℝ → ℝ}
    (hγ : Function.Periodic γ 1) (hh : Function.Periodic h 1) (t s : ℝ) :
    verticalBand γ h (1 / 4) (t + 1, s) = verticalBand γ h (1 / 4) (t, s) := by
  simp only [verticalBand, hγ t, hh t]

/-- Over a constant curve the band of the vertical framing is a single vertical segment and no
family of bands: the vertical framing makes sense for a knot whose projection to the disc is an
immersion. -/
theorem not_isBandFamily_verticalKnot_const (x : Opens.interior twicePuncturedDisc) (h : ℝ → ℝ) :
    ¬ IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand (fun _ => x) h (1 / 4) := by
  intro hb
  exact not_injective_mfderiv_of_fst_eventuallyEq_const (x := x) (p := (0, 0))
    ((hb.1 0).mdifferentiableAt (by simp)) (Filter.Eventually.of_forall fun _ => rfl)
    (hb.2.2.1 0 0 0 (by simp))

/-- The derivative of the angle `2πt`. -/
theorem hasDerivAt_two_pi_mul (t : ℝ) : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
  simpa using (hasDerivAt_id t).const_mul (2 * π)

/-- The velocity of a circle of radius `r ≠ 0` that is run through at constant speed vanishes
nowhere. -/
theorem circle_velocity_ne_zero {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    (!₂[r * (-sin (2 * π * t) * (2 * π)), r * (cos (2 * π * t) * (2 * π))] :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h0
  have h1 := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hs : sin (2 * π * t) = 0 := by
    have := (mul_eq_zero.1 ((mul_eq_zero.1 h1.1).resolve_left hr)).resolve_right hpi
    linarith
  have hc : cos (2 * π * t) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 h1.2).resolve_left hr)).resolve_right hpi
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [hs, hc] at this
  norm_num at this

/-! ### The loop around the first hole -/

/-- The band `firstLoop` never takes the default value of `toDisc`: its point of parameters
`(t, s)` lies over the point `(-2 + 5 / 4 cos 2πt, 5 / 4 sin 2πt)` of the plane. -/
theorem coe_firstLoop (t s : ℝ) :
    ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)] :=
  coe_toDisc (circle_neg_two_mem_interior_twicePuncturedDisc _)

/-- The band `firstLoop` lies between the heights `-1 / 4` and `1 / 4` over the strip
`ℝ × [-1, 1]`, the second parameter running upwards. -/
theorem firstLoop_snd (t s : ℝ) : (firstLoop (t, s)).2 = s / 4 := by
  simp only [firstLoop, verticalBand]
  ring

/-- The band `firstLoop` has period `1` in its first parameter. -/
theorem firstLoop_add_one (t s : ℝ) : firstLoop (t + 1, s) = firstLoop (t, s) := by
  simp only [firstLoop, verticalBand, angle, mul_add, mul_one, cos_add_two_pi,
    sin_add_two_pi]

/-- The loop around the first hole starts at `(-3 / 4, 0)`, passes through `(-2, 5 / 4)` after a
quarter of its period and through `(-13 / 4, 0)` after half of it: it runs counterclockwise. -/
theorem firstLoop_values :
    ((firstLoop (0, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[-3 / 4, 0] ∧
      ((firstLoop (1 / 4, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[-2, 5 / 4] ∧
      ((firstLoop (1 / 2, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[-13 / 4, 0] := by
  have h1 : 2 * π * (1 / 4) = π / 2 := by ring
  have h2 : 2 * π * (1 / 2) = π := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_firstLoop, mul_zero, cos_zero, sin_zero]
    norm_num
  · rw [coe_firstLoop, h1, cos_pi_div_two, sin_pi_div_two]
    norm_num
  · rw [coe_firstLoop, h2, cos_pi, sin_pi]
    norm_num

/-- Every point under the band `firstLoop` is at distance `5 / 4` from the centre `(-2, 0)` of
the first hole. -/
theorem dist_firstLoop (t s : ℝ) :
    dist ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) !₂[-2, 0] = 5 / 4 := by
  rw [coe_firstLoop, dist_euclidean_two]
  have h := cos_sq_add_sin_sq (2 * π * t)
  have e : (-2 + 5 / 4 * cos (2 * π * t) - -2) ^ 2 + (5 / 4 * sin (2 * π * t) - 0) ^ 2 =
      (5 / 4) ^ 2 := by
    have : (-2 + 5 / 4 * cos (2 * π * t) - -2) ^ 2 + (5 / 4 * sin (2 * π * t) - 0) ^ 2 =
        (5 / 4) ^ 2 * (cos (2 * π * t) ^ 2 + sin (2 * π * t) ^ 2) := by ring
    rw [this, h, mul_one]
  rw [e, Real.sqrt_sq (by norm_num)]

/-- The points of the disc under the band `firstLoop` form the circle of radius `5 / 4` about
the centre `(-2, 0)` of the first hole: the loop bounds the disc of radius `5 / 4` about this
centre, which contains the first hole, of radius `1`. -/
theorem range_firstLoop :
    range (fun t : ℝ => ((firstLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) =
      Metric.sphere !₂[-2, 0] (5 / 4) := by
  ext p
  simp only [mem_range, Metric.mem_sphere]
  constructor
  · rintro ⟨t, rfl⟩
    exact dist_firstLoop t 0
  · intro hp
    rw [← euclidean_two_eta p, dist_euclidean_two] at hp
    have h1 : (p 0 - -2) ^ 2 + (p 1 - 0) ^ 2 = (5 / 4) ^ 2 := by
      have h2 := Real.sq_sqrt (add_nonneg (sq_nonneg (p 0 - -2)) (sq_nonneg (p 1 - 0)))
      rw [hp] at h2
      linarith
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq (a := (p 0 + 2) / (5 / 4)) (b := p 1 / (5 / 4))
      (by field_simp; linarith)
    refine ⟨t, ?_⟩
    rw [coe_firstLoop, hc, hs]
    refine Eq.trans ?_ (euclidean_two_eta p)
    rw [euclidean_two_eq_iff]
    exact ⟨by field_simp; ring, by field_simp⟩

/-- The second hole is not enclosed by the loop around the first one: every point under the
band `firstLoop` is at distance at least `11 / 4` from the centre `(2, 0)` of the second hole,
which is more than the radius `5 / 4` of the loop. -/
theorem le_dist_firstLoop (t s : ℝ) :
    11 / 4 ≤ dist ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] := by
  rw [coe_firstLoop, dist_euclidean_two]
  refine Real.le_sqrt_of_sq_le ?_
  have h := cos_sq_add_sin_sq (2 * π * t)
  nlinarith [cos_le_one (2 * π * t)]

/-- The loop around the first hole meets the horizontal axis exactly at the points
`(-13 / 4, 0)` and `(-3 / 4, 0)`: once on the arc from `(-4, 0)` to `(-3, 0)`, between the hole
and the outer boundary circle, and once on the arc from `(-1, 0)` to `(1, 0)`, between the two
holes. -/
theorem firstLoop_axis {t s : ℝ}
    (h : ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0) :
    ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = -13 / 4 ∨
      ((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = -3 / 4 := by
  rw [coe_firstLoop] at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  have h1 : sin (2 * π * t) = 0 := by linarith
  have h2 := sin_sq_add_cos_sq (2 * π * t)
  rw [h1] at h2
  have h3 : (cos (2 * π * t) + 1) * (cos (2 * π * t) - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · left
    linarith
  · right
    linarith

/-- The loop around the first hole is a simple closed curve: two parameters with the same point
differ by an integer. -/
theorem firstLoop_fst_inj {t t' s s' : ℝ} (h : (firstLoop (t, s)).1 = (firstLoop (t', s')).1) :
    ∃ k : ℤ, t' = t + k := by
  have h1 := congrArg Subtype.val h
  rw [coe_firstLoop, coe_firstLoop, euclidean_two_eq_iff] at h1
  exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith [h1.1]) (by linarith [h1.2])

/-- The band `firstLoop` is a family of bands with one member, so that the set it sweeps out is
a framed knot in the thickened disc. -/
theorem isBandFamily_firstLoop :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => firstLoop := by
  refine isBandFamily_of_planeCurve
    (c := fun t => !₂[-2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)])
    (c' := fun t => !₂[5 / 4 * (-sin (2 * π * t) * (2 * π)), 5 / 4 * (cos (2 * π * t) * (2 * π))])
    (h := fun _ => 0) (fun _ => circle_neg_two_mem_interior_twicePuncturedDisc _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop)) contDiff_const (fun t => ?_)
    (fun _ => rfl) (fun t => ?_) (circle_velocity_ne_zero (by norm_num))
    (fun t t' heq => Or.inl ?_)
  · simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · exact hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul (5 / 4)).const_add (-2))
      ((hasDerivAt_two_pi_mul t).sin.const_mul (5 / 4))
  · rw [euclidean_two_eq_iff] at heq
    exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith [heq.1]) (by linarith [heq.2])

/-! ### The loop around the second hole -/

/-- The band `secondLoop` never takes the default value of `toDisc`: its point of parameters
`(t, s)` lies over the point `(2 + 5 / 4 cos 2πt, 5 / 4 sin 2πt)` of the plane. -/
theorem coe_secondLoop (t s : ℝ) :
    ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)] :=
  coe_toDisc (circle_two_mem_interior_twicePuncturedDisc _)

/-- The band `secondLoop` lies between the heights `-1 / 4` and `1 / 4` over the strip
`ℝ × [-1, 1]`, the second parameter running upwards. -/
theorem secondLoop_snd (t s : ℝ) : (secondLoop (t, s)).2 = s / 4 := by
  simp only [secondLoop, verticalBand]
  ring

/-- The band `secondLoop` has period `1` in its first parameter. -/
theorem secondLoop_add_one (t s : ℝ) : secondLoop (t + 1, s) = secondLoop (t, s) := by
  simp only [secondLoop, verticalBand, angle, mul_add, mul_one, cos_add_two_pi,
    sin_add_two_pi]

/-- The loop around the second hole starts at `(13 / 4, 0)`, passes through `(2, 5 / 4)` after a
quarter of its period and through `(3 / 4, 0)` after half of it: it runs counterclockwise. -/
theorem secondLoop_values :
    ((secondLoop (0, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[13 / 4, 0] ∧
      ((secondLoop (1 / 4, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[2, 5 / 4] ∧
      ((secondLoop (1 / 2, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[3 / 4, 0] := by
  have h1 : 2 * π * (1 / 4) = π / 2 := by ring
  have h2 : 2 * π * (1 / 2) = π := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_secondLoop, mul_zero, cos_zero, sin_zero]
    norm_num
  · rw [coe_secondLoop, h1, cos_pi_div_two, sin_pi_div_two]
    norm_num
  · rw [coe_secondLoop, h2, cos_pi, sin_pi]
    norm_num

/-- Every point under the band `secondLoop` is at distance `5 / 4` from the centre `(2, 0)` of
the second hole. -/
theorem dist_secondLoop (t s : ℝ) :
    dist ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] = 5 / 4 := by
  rw [coe_secondLoop, dist_euclidean_two]
  have h := cos_sq_add_sin_sq (2 * π * t)
  have e : (2 + 5 / 4 * cos (2 * π * t) - 2) ^ 2 + (5 / 4 * sin (2 * π * t) - 0) ^ 2 =
      (5 / 4) ^ 2 := by
    have : (2 + 5 / 4 * cos (2 * π * t) - 2) ^ 2 + (5 / 4 * sin (2 * π * t) - 0) ^ 2 =
        (5 / 4) ^ 2 * (cos (2 * π * t) ^ 2 + sin (2 * π * t) ^ 2) := by ring
    rw [this, h, mul_one]
  rw [e, Real.sqrt_sq (by norm_num)]

/-- The points of the disc under the band `secondLoop` form the circle of radius `5 / 4` about
the centre `(2, 0)` of the second hole: the loop bounds the disc of radius `5 / 4` about this
centre, which contains the second hole, of radius `1`. -/
theorem range_secondLoop :
    range (fun t : ℝ => ((secondLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) =
      Metric.sphere !₂[2, 0] (5 / 4) := by
  ext p
  simp only [mem_range, Metric.mem_sphere]
  constructor
  · rintro ⟨t, rfl⟩
    exact dist_secondLoop t 0
  · intro hp
    rw [← euclidean_two_eta p, dist_euclidean_two] at hp
    have h1 : (p 0 - 2) ^ 2 + (p 1 - 0) ^ 2 = (5 / 4) ^ 2 := by
      have h2 := Real.sq_sqrt (add_nonneg (sq_nonneg (p 0 - 2)) (sq_nonneg (p 1 - 0)))
      rw [hp] at h2
      linarith
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq (a := (p 0 - 2) / (5 / 4)) (b := p 1 / (5 / 4))
      (by field_simp; linarith)
    refine ⟨t, ?_⟩
    rw [coe_secondLoop, hc, hs]
    refine Eq.trans ?_ (euclidean_two_eta p)
    rw [euclidean_two_eq_iff]
    exact ⟨by field_simp; ring, by field_simp⟩

/-- The first hole is not enclosed by the loop around the second one: every point under the
band `secondLoop` is at distance at least `11 / 4` from the centre `(-2, 0)` of the first hole,
which is more than the radius `5 / 4` of the loop. -/
theorem le_dist_secondLoop (t s : ℝ) :
    11 / 4 ≤ dist ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) !₂[-2, 0] := by
  rw [coe_secondLoop, dist_euclidean_two]
  refine Real.le_sqrt_of_sq_le ?_
  have h := cos_sq_add_sin_sq (2 * π * t)
  nlinarith [neg_one_le_cos (2 * π * t)]

/-- The loop around the second hole meets the horizontal axis exactly at the points
`(3 / 4, 0)` and `(13 / 4, 0)`: once on the arc from `(-1, 0)` to `(1, 0)`, between the two
holes, and once on the arc from `(3, 0)` to `(4, 0)`, between the hole and the outer boundary
circle. -/
theorem secondLoop_axis {t s : ℝ}
    (h : ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0) :
    ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = 3 / 4 ∨
      ((secondLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = 13 / 4 := by
  rw [coe_secondLoop] at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  have h1 : sin (2 * π * t) = 0 := by linarith
  have h2 := sin_sq_add_cos_sq (2 * π * t)
  rw [h1] at h2
  have h3 : (cos (2 * π * t) + 1) * (cos (2 * π * t) - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · left
    linarith
  · right
    linarith

/-- The loop around the second hole is a simple closed curve: two parameters with the same
point differ by an integer. -/
theorem secondLoop_fst_inj {t t' s s' : ℝ}
    (h : (secondLoop (t, s)).1 = (secondLoop (t', s')).1) : ∃ k : ℤ, t' = t + k := by
  have h1 := congrArg Subtype.val h
  rw [coe_secondLoop, coe_secondLoop, euclidean_two_eq_iff] at h1
  exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith [h1.1]) (by linarith [h1.2])

/-- The band `secondLoop` is a family of bands with one member, so that the set it sweeps out is
a framed knot in the thickened disc. -/
theorem isBandFamily_secondLoop :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => secondLoop := by
  refine isBandFamily_of_planeCurve
    (c := fun t => !₂[2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)])
    (c' := fun t => !₂[5 / 4 * (-sin (2 * π * t) * (2 * π)), 5 / 4 * (cos (2 * π * t) * (2 * π))])
    (h := fun _ => 0) (fun _ => circle_two_mem_interior_twicePuncturedDisc _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop)) contDiff_const (fun t => ?_)
    (fun _ => rfl) (fun t => ?_) (circle_velocity_ne_zero (by norm_num))
    (fun t t' heq => Or.inl ?_)
  · simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · exact hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul (5 / 4)).const_add 2)
      ((hasDerivAt_two_pi_mul t).sin.const_mul (5 / 4))
  · rw [euclidean_two_eq_iff] at heq
    exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith [heq.1]) (by linarith [heq.2])

/-- The loops around the two holes are disjoint. -/
theorem firstLoop_fst_ne_secondLoop_fst (p q : ℝ × ℝ) : (firstLoop p).1 ≠ (secondLoop q).1 := by
  intro h
  have h1 := congrArg Subtype.val h
  rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), coe_firstLoop, coe_secondLoop,
    euclidean_two_eq_iff] at h1
  linarith [h1.1, cos_le_one (2 * π * p.1), neg_one_le_cos (2 * π * q.1)]

/-- The half-turn of the disc about its centre, which exchanges the two holes, carries the loop
around the first hole to the loop around the second one. -/
theorem coe_secondLoop_add_half (t s : ℝ) :
    ((secondLoop (t + 1 / 2, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      -((firstLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) := by
  have h : 2 * π * (t + 1 / 2) = 2 * π * t + π := by ring
  rw [coe_secondLoop, coe_firstLoop, h, cos_add_pi, sin_add_pi, neg_euclidean_two,
    euclidean_two_eq_iff]
  exact ⟨by ring, by ring⟩

/-! ### The loop around both holes -/

/-- The band `outerLoop` never takes the default value of `toDisc`: its point of parameters
`(t, s)` lies over the point `(15 / 4 cos 2πt, 15 / 4 sin 2πt)` of the plane. -/
theorem coe_outerLoop (t s : ℝ) :
    ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[15 / 4 * cos (2 * π * t), 15 / 4 * sin (2 * π * t)] :=
  coe_toDisc (circle_zero_mem_interior_twicePuncturedDisc _)

/-- The band `outerLoop` lies between the heights `-1 / 4` and `1 / 4` over the strip
`ℝ × [-1, 1]`, the second parameter running upwards. -/
theorem outerLoop_snd (t s : ℝ) : (outerLoop (t, s)).2 = s / 4 := by
  simp only [outerLoop, verticalBand]
  ring

/-- The band `outerLoop` has period `1` in its first parameter. -/
theorem outerLoop_add_one (t s : ℝ) : outerLoop (t + 1, s) = outerLoop (t, s) := by
  simp only [outerLoop, verticalBand, angle, mul_add, mul_one, cos_add_two_pi,
    sin_add_two_pi]

/-- The loop around both holes starts at `(15 / 4, 0)`, passes through `(0, 15 / 4)` after a
quarter of its period and through `(-15 / 4, 0)` after half of it: it runs counterclockwise. -/
theorem outerLoop_values :
    ((outerLoop (0, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[15 / 4, 0] ∧
      ((outerLoop (1 / 4, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 15 / 4] ∧
      ((outerLoop (1 / 2, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[-15 / 4, 0] := by
  have h1 : 2 * π * (1 / 4) = π / 2 := by ring
  have h2 : 2 * π * (1 / 2) = π := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [coe_outerLoop, mul_zero, cos_zero, sin_zero]
    norm_num
  · rw [coe_outerLoop, h1, cos_pi_div_two, sin_pi_div_two]
    norm_num
  · rw [coe_outerLoop, h2, cos_pi, sin_pi]
    norm_num

/-- Every point under the band `outerLoop` is at distance `15 / 4` from the centre of the
disc. -/
theorem dist_outerLoop (t s : ℝ) :
    dist ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = 15 / 4 := by
  rw [coe_outerLoop, ← euclidean_two_zero, dist_euclidean_two]
  have h := cos_sq_add_sin_sq (2 * π * t)
  have e : (15 / 4 * cos (2 * π * t) - 0) ^ 2 + (15 / 4 * sin (2 * π * t) - 0) ^ 2 =
      (15 / 4) ^ 2 := by
    have : (15 / 4 * cos (2 * π * t) - 0) ^ 2 + (15 / 4 * sin (2 * π * t) - 0) ^ 2 =
        (15 / 4) ^ 2 * (cos (2 * π * t) ^ 2 + sin (2 * π * t) ^ 2) := by ring
    rw [this, h, mul_one]
  rw [e, Real.sqrt_sq (by norm_num)]

/-- The points of the disc under the band `outerLoop` form the circle of radius `15 / 4` about
the centre of the disc: the loop bounds the disc of radius `15 / 4`, which contains both holes,
and it is parallel to the outer boundary circle, of radius `4`. -/
theorem range_outerLoop :
    range (fun t : ℝ => ((outerLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) =
      Metric.sphere 0 (15 / 4) := by
  ext p
  simp only [mem_range, Metric.mem_sphere]
  constructor
  · rintro ⟨t, rfl⟩
    exact dist_outerLoop t 0
  · intro hp
    rw [← euclidean_two_eta p, ← euclidean_two_zero, dist_euclidean_two] at hp
    have h1 : (p 0 - 0) ^ 2 + (p 1 - 0) ^ 2 = (15 / 4) ^ 2 := by
      have h2 := Real.sq_sqrt (add_nonneg (sq_nonneg (p 0 - 0)) (sq_nonneg (p 1 - 0)))
      rw [hp] at h2
      linarith
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq (a := p 0 / (15 / 4)) (b := p 1 / (15 / 4))
      (by field_simp; linarith)
    refine ⟨t, ?_⟩
    rw [coe_outerLoop, hc, hs]
    refine Eq.trans ?_ (euclidean_two_eta p)
    rw [euclidean_two_eq_iff]
    exact ⟨by field_simp, by field_simp⟩

/-- The loop around both holes encloses them: every point under the band `outerLoop` lies
outside the closed disc of radius `3` about the centre of the disc, which contains both holes. -/
theorem lt_dist_outerLoop (t s : ℝ) :
    3 < dist ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 := by
  rw [dist_outerLoop]
  norm_num

/-- The loop around both holes meets the horizontal axis exactly at the points `(-15 / 4, 0)`
and `(15 / 4, 0)`: once on each of the arcs between a hole and the outer boundary circle, and
not between the two holes. -/
theorem outerLoop_axis {t s : ℝ}
    (h : ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0) :
    ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = -15 / 4 ∨
      ((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = 15 / 4 := by
  rw [coe_outerLoop] at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  have h1 : sin (2 * π * t) = 0 := by linarith
  have h2 := sin_sq_add_cos_sq (2 * π * t)
  rw [h1] at h2
  have h3 : (cos (2 * π * t) + 1) * (cos (2 * π * t) - 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 h3 with h4 | h4
  · left
    linarith
  · right
    linarith

/-- The loop around both holes is a simple closed curve: two parameters with the same point
differ by an integer. -/
theorem outerLoop_fst_inj {t t' s s' : ℝ} (h : (outerLoop (t, s)).1 = (outerLoop (t', s')).1) :
    ∃ k : ℤ, t' = t + k := by
  have h1 := congrArg Subtype.val h
  rw [coe_outerLoop, coe_outerLoop, euclidean_two_eq_iff] at h1
  exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith [h1.1]) (by linarith [h1.2])

/-- The band `outerLoop` is a family of bands with one member, so that the set it sweeps out is
a framed knot in the thickened disc. -/
theorem isBandFamily_outerLoop :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => outerLoop := by
  refine isBandFamily_of_planeCurve
    (c := fun t => !₂[15 / 4 * cos (2 * π * t), 15 / 4 * sin (2 * π * t)])
    (c' := fun t =>
      !₂[15 / 4 * (-sin (2 * π * t) * (2 * π)), 15 / 4 * (cos (2 * π * t) * (2 * π))])
    (h := fun _ => 0) (fun _ => circle_zero_mem_interior_twicePuncturedDisc _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop)) contDiff_const (fun t => ?_)
    (fun _ => rfl) (fun t => ?_) (circle_velocity_ne_zero (by norm_num))
    (fun t t' heq => Or.inl ?_)
  · simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · exact hasDerivAt_euclidean_two ((hasDerivAt_two_pi_mul t).cos.const_mul (15 / 4))
      ((hasDerivAt_two_pi_mul t).sin.const_mul (15 / 4))
  · rw [euclidean_two_eq_iff] at heq
    exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith [heq.1]) (by linarith [heq.2])

/-- The loop around both holes is disjoint from the loop around the first hole. -/
theorem firstLoop_fst_ne_outerLoop_fst (p q : ℝ × ℝ) : (firstLoop p).1 ≠ (outerLoop q).1 := by
  intro h
  have h1 := congrArg Subtype.val h
  rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), coe_firstLoop, coe_outerLoop,
    euclidean_two_eq_iff] at h1
  have ha := cos_sq_add_sin_sq (2 * π * p.1)
  have hb := cos_sq_add_sin_sq (2 * π * q.1)
  have h2 : (-2 + 5 / 4 * cos (2 * π * p.1)) ^ 2 + (5 / 4 * sin (2 * π * p.1)) ^ 2 =
      (15 / 4) ^ 2 := by
    rw [h1.1, h1.2]
    have : (15 / 4 * cos (2 * π * q.1)) ^ 2 + (15 / 4 * sin (2 * π * q.1)) ^ 2 =
        (15 / 4) ^ 2 * (cos (2 * π * q.1) ^ 2 + sin (2 * π * q.1) ^ 2) := by ring
    rw [this, hb, mul_one]
  nlinarith [neg_one_le_cos (2 * π * p.1)]

/-- The loop around both holes is disjoint from the loop around the second hole. -/
theorem secondLoop_fst_ne_outerLoop_fst (p q : ℝ × ℝ) : (secondLoop p).1 ≠ (outerLoop q).1 := by
  intro h
  have h1 := congrArg Subtype.val h
  rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := q), coe_secondLoop, coe_outerLoop,
    euclidean_two_eq_iff] at h1
  have ha := cos_sq_add_sin_sq (2 * π * p.1)
  have hb := cos_sq_add_sin_sq (2 * π * q.1)
  have h2 : (2 + 5 / 4 * cos (2 * π * p.1)) ^ 2 + (5 / 4 * sin (2 * π * p.1)) ^ 2 =
      (15 / 4) ^ 2 := by
    rw [h1.1, h1.2]
    have : (15 / 4 * cos (2 * π * q.1)) ^ 2 + (15 / 4 * sin (2 * π * q.1)) ^ 2 =
        (15 / 4) ^ 2 * (cos (2 * π * q.1) ^ 2 + sin (2 * π * q.1) ^ 2) := by ring
    rw [this, hb, mul_one]
  nlinarith [cos_le_one (2 * π * p.1)]

/-- The half-turn of the disc about its centre carries the loop around both holes to itself. -/
theorem coe_outerLoop_add_half (t s : ℝ) :
    ((outerLoop (t + 1 / 2, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      -((outerLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) := by
  have h : 2 * π * (t + 1 / 2) = 2 * π * t + π := by ring
  rw [coe_outerLoop, coe_outerLoop, h, cos_add_pi, sin_add_pi, neg_euclidean_two,
    euclidean_two_eq_iff]
  exact ⟨by ring, by ring⟩

/-! ### The figure-eight curve -/

/-- Two parameters with the same point of the figure-eight curve differ by an integer, or the
values of `cos 2πt` at them differ by `2`. -/
theorem eight_separated {t t' : ℝ}
    (heq : (!₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)] :
        EuclideanSpace ℝ (Fin 2)) =
      !₂[10 / 3 * sin (2 * π * t'), 10 / 3 * sin (2 * π * t') * cos (2 * π * t')]) :
    (∃ k : ℤ, t' = t + k) ∨ |cos (2 * π * t) - cos (2 * π * t')| = 2 := by
  rw [euclidean_two_eq_iff] at heq
  have hs : sin (2 * π * t) = sin (2 * π * t') := by linarith [heq.1]
  by_cases hc : cos (2 * π * t) = cos (2 * π * t')
  · exact Or.inl (exists_int_eq_add_of_cos_eq_of_sin_eq hc hs)
  · right
    have h3 : sin (2 * π * t) * (cos (2 * π * t) - cos (2 * π * t')) = 0 := by
      have := heq.2
      rw [← hs] at this
      linarith
    have h0 : sin (2 * π * t) = 0 := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hc)
    have ha := sin_sq_add_cos_sq (2 * π * t)
    have hb := sin_sq_add_cos_sq (2 * π * t')
    rw [← hs, h0] at hb
    rw [h0] at ha
    have h6 : (cos (2 * π * t) - cos (2 * π * t')) * (cos (2 * π * t) + cos (2 * π * t')) = 0 := by
      nlinarith
    have h7 : cos (2 * π * t) + cos (2 * π * t') = 0 :=
      (mul_eq_zero.1 h6).resolve_left (sub_ne_zero.2 hc)
    have h8 : (cos (2 * π * t) - cos (2 * π * t')) ^ 2 = 2 ^ 2 := by nlinarith
    rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 h8]
    norm_num

/-- The velocity of the figure-eight curve. -/
theorem hasDerivAt_eight (t : ℝ) :
    HasDerivAt (fun t => (!₂[10 / 3 * sin (2 * π * t),
        10 / 3 * sin (2 * π * t) * cos (2 * π * t)] : EuclideanSpace ℝ (Fin 2)))
      !₂[10 / 3 * (cos (2 * π * t) * (2 * π)),
        10 / 3 * (cos (2 * π * t) * (2 * π)) * cos (2 * π * t) +
          10 / 3 * sin (2 * π * t) * (-sin (2 * π * t) * (2 * π))] t :=
  hasDerivAt_euclidean_two ((hasDerivAt_two_pi_mul t).sin.const_mul (10 / 3))
    (((hasDerivAt_two_pi_mul t).sin.const_mul (10 / 3)).mul (hasDerivAt_two_pi_mul t).cos)

/-- The velocity of the figure-eight curve vanishes nowhere. -/
theorem eight_velocity_ne_zero (t : ℝ) :
    (!₂[10 / 3 * (cos (2 * π * t) * (2 * π)),
      10 / 3 * (cos (2 * π * t) * (2 * π)) * cos (2 * π * t) +
        10 / 3 * sin (2 * π * t) * (-sin (2 * π * t) * (2 * π))] :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h0
  have h1 := euclidean_two_eq_iff.1 (h0.trans euclidean_two_zero.symm)
  have hpi : (2 * π) ≠ 0 := by positivity
  have hc : cos (2 * π * t) = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 h1.1).resolve_left (by norm_num))).resolve_right hpi
  have h2 := h1.2
  rw [hc] at h2
  have h3 : sin (2 * π * t) * sin (2 * π * t) * (2 * π) = 0 := by linarith
  have hs : sin (2 * π * t) = 0 := by
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact mul_self_eq_zero.1 h4
    · exact absurd h4 hpi
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [hs, hc] at this
  norm_num at this

/-! ### The figure-eight knot `γ` -/

/-- The band `eightLoop` never takes the default value of `toDisc`: its point of parameters
`(t, s)` lies over the point `(10 / 3 sin 2πt, 10 / 3 sin 2πt cos 2πt)` of the plane. -/
theorem coe_eightLoop (t s : ℝ) :
    ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)] :=
  coe_toDisc (eight_mem_interior_twicePuncturedDisc _)

/-- Over the point of parameter `t`, the band `eightLoop` lies between the heights
`cos 2πt - 1 / 4` and `cos 2πt + 1 / 4`, the second parameter running upwards. -/
theorem eightLoop_snd (t s : ℝ) : (eightLoop (t, s)).2 = cos (2 * π * t) + s / 4 := by
  simp only [eightLoop, verticalBand, angle]
  ring

/-- The band `eightLoop` has period `1` in its first parameter. -/
theorem eightLoop_add_one (t s : ℝ) : eightLoop (t + 1, s) = eightLoop (t, s) := by
  simp only [eightLoop, eightCurve, verticalBand, angle, mul_add, mul_one,
    cos_add_two_pi, sin_add_two_pi]

/-- The curve under the band `eightLoop` passes through the centre of the disc at the parameters
`0` and `1 / 2`: the centre is a double point. -/
theorem eightLoop_double_point (s : ℝ) :
    ((eightLoop (0, s)).1 : EuclideanSpace ℝ (Fin 2)) = 0 ∧
      ((eightLoop (1 / 2, s)).1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  have h2 : 2 * π * (1 / 2) = π := by ring
  refine ⟨?_, ?_⟩
  · rw [coe_eightLoop, mul_zero, sin_zero, ← euclidean_two_zero, euclidean_two_eq_iff]
    norm_num
  · rw [coe_eightLoop, h2, sin_pi, ← euclidean_two_zero, euclidean_two_eq_iff]
    norm_num

/-- The centre is the only double point of the curve under the band `eightLoop`: two parameters
with the same point differ by an integer, or the point is the centre of the disc. -/
theorem eightLoop_fst_eq_imp {t t' s s' : ℝ} (h : (eightLoop (t, s)).1 = (eightLoop (t', s')).1) :
    (∃ k : ℤ, t' = t + k) ∨ ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  have h1 := congrArg Subtype.val h
  rw [coe_eightLoop, coe_eightLoop, euclidean_two_eq_iff] at h1
  have hs : sin (2 * π * t) = sin (2 * π * t') := by linarith [h1.1]
  by_cases h0 : sin (2 * π * t) = 0
  · right
    rw [coe_eightLoop, h0, ← euclidean_two_zero, euclidean_two_eq_iff]
    norm_num
  · left
    have h3 : 10 / 3 * sin (2 * π * t) * (cos (2 * π * t) - cos (2 * π * t')) = 0 := by
      have := h1.2
      rw [← hs] at this
      linarith
    have hc : cos (2 * π * t) = cos (2 * π * t') := by
      have := (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (by norm_num) h0)
      linarith
    exact exists_int_eq_add_of_cos_eq_of_sin_eq hc hs

/-- The two lobes of the figure-eight curve: between the parameters `0` and `1 / 2` the curve
under the band `eightLoop` lies to the right of the vertical axis, where the second hole is, and
between `1 / 2` and `1` to the left of it, where the first hole is. -/
theorem eightLoop_lobes (t s : ℝ) :
    (0 < t → t < 1 / 2 → 0 < ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0) ∧
      (1 / 2 < t → t < 1 → ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 < 0) := by
  rw [coe_eightLoop]
  simp only [Matrix.cons_val_zero]
  refine ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩
  · have hs : 0 < sin (2 * π * t) :=
      sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
    positivity
  · have hs : sin (2 * π * t - 2 * π) < 0 :=
      sin_neg_of_neg_of_neg_pi_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [sin_sub_two_pi] at hs
    linarith

/-- The curve under the band `eightLoop` meets the horizontal axis only at the centre and at the
points `(10 / 3, 0)` and `(-10 / 3, 0)`: once on the arc between the two holes and once on each
of the arcs between a hole and the outer boundary circle, so that each lobe goes around one
hole. -/
theorem eightLoop_axis {t s : ℝ}
    (h : ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0) :
    ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = 0 ∨
      ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = 10 / 3 ∨
      ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = -10 / 3 := by
  rw [coe_eightLoop] at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  rcases mul_eq_zero.1 h with h1 | h1
  · left
    exact h1
  · have h2 := sin_sq_add_cos_sq (2 * π * t)
    rw [h1] at h2
    have h3 : (sin (2 * π * t) - 1) * (sin (2 * π * t) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · right; left
      linarith
    · right; right
      linarith

/-- The curve under the band `eightLoop` meets the vertical axis only at the centre of the
disc, its double point. -/
theorem eightLoop_vertical_axis {t s : ℝ}
    (h : ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = 0) :
    ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  rw [coe_eightLoop] at h ⊢
  simp only [Matrix.cons_val_zero] at h
  rw [h, zero_mul, euclidean_two_zero]

/-- The outermost points of the two lobes: the curve under the band `eightLoop` is at
`(10 / 3, 0)` after a quarter of its period and at `(-10 / 3, 0)` after three quarters. -/
theorem eightLoop_values :
    ((eightLoop (1 / 4, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[10 / 3, 0] ∧
      ((eightLoop (3 / 4, 0)).1 : EuclideanSpace ℝ (Fin 2)) = !₂[-10 / 3, 0] := by
  have h1 : 2 * π * (1 / 4) = π / 2 := by ring
  have h2 : 2 * π * (3 / 4) = π / 2 + π := by ring
  refine ⟨?_, ?_⟩
  · rw [coe_eightLoop, h1, sin_pi_div_two, cos_pi_div_two, euclidean_two_eq_iff]
    norm_num
  · rw [coe_eightLoop, h2, sin_add_pi, cos_add_pi, sin_pi_div_two, cos_pi_div_two,
      euclidean_two_eq_iff]
    norm_num

/-- The branch of the knot `γ` through the parameter `0` passes through the centre of the disc
with velocity `(20π / 3, 20π / 3)`: it rises from the lower left to the upper right. -/
theorem hasDerivAt_eightLoop_zero :
    HasDerivAt (fun t : ℝ => ((eightLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2)))
      !₂[20 / 3 * π, 20 / 3 * π] 0 := by
  have e : (fun t : ℝ => ((eightLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) =
      fun t => !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)] :=
    funext fun t => coe_eightLoop t 0
  have h := hasDerivAt_eight 0
  rw [mul_zero, cos_zero, sin_zero] at h
  rw [e]
  convert h using 1
  rw [euclidean_two_eq_iff]
  exact ⟨by ring, by ring⟩

/-- The branch of the knot `γ` through the parameter `1 / 2` passes through the centre of the
disc with velocity `(-20π / 3, 20π / 3)`, the velocity of the other branch turned
counterclockwise by a quarter turn: it rises from the lower right to the upper left. -/
theorem hasDerivAt_eightLoop_half :
    HasDerivAt (fun t : ℝ => ((eightLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2)))
      !₂[-(20 / 3 * π), 20 / 3 * π] (1 / 2) := by
  have e : (fun t : ℝ => ((eightLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) =
      fun t => !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)] :=
    funext fun t => coe_eightLoop t 0
  have h := hasDerivAt_eight (1 / 2)
  rw [show 2 * π * (1 / 2) = π by ring, cos_pi, sin_pi] at h
  rw [e]
  convert h using 1
  rw [euclidean_two_eq_iff]
  exact ⟨by ring, by ring⟩

/-- The crossing of the knot `γ`: over the centre of the disc, the branch through `t = 0`, which
rises from the lower left to the upper right, is at height `1`, and the branch through
`t = 1 / 2` is at height `-1`. -/
theorem eightLoop_crossing :
    (eightLoop (0, 0)).1 = (eightLoop (1 / 2, 0)).1 ∧ (eightLoop (0, 0)).2 = 1 ∧
      (eightLoop (1 / 2, 0)).2 = -1 := by
  have h2 : 2 * π * (1 / 2) = π := by ring
  refine ⟨Subtype.ext ?_, ?_, ?_⟩
  · rw [(eightLoop_double_point 0).1, (eightLoop_double_point 0).2]
  · rw [eightLoop_snd, mul_zero, cos_zero]
    norm_num
  · rw [eightLoop_snd, h2, cos_pi]
    norm_num

/-- The velocity of the curve under the band `eightLoop`, at every parameter. -/
theorem hasDerivAt_eightLoop (t : ℝ) :
    HasDerivAt (fun t : ℝ => ((eightLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2)))
      !₂[10 / 3 * (cos (2 * π * t) * (2 * π)),
        10 / 3 * (cos (2 * π * t) * (2 * π)) * cos (2 * π * t) +
          10 / 3 * sin (2 * π * t) * (-sin (2 * π * t) * (2 * π))] t := by
  have e : (fun t : ℝ => ((eightLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) =
      fun t => !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)] :=
    funext fun t => coe_eightLoop t 0
  rw [e]
  exact hasDerivAt_eight t

/-- At a double point of the figure-eight curve where the two branches are at different heights
`cos 2πt₁ > cos 2πt₂`, the velocity of the upper branch is `(20π / 3, 20π / 3)` and that of the
lower branch `(-20π / 3, 20π / 3)`. -/
theorem eight_velocities_of_crossing {t₁ t₂ : ℝ} {u v : EuclideanSpace ℝ (Fin 2)}
    (hp : (eightLoop (t₁, 0)).1 = (eightLoop (t₂, 0)).1)
    (hh : cos (2 * π * t₂) < cos (2 * π * t₁))
    (hu : HasDerivAt (fun t : ℝ => ((eightLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) u t₁)
    (hv : HasDerivAt (fun t : ℝ => ((eightLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) v t₂) :
    u = !₂[20 / 3 * π, 20 / 3 * π] ∧ v = !₂[-(20 / 3 * π), 20 / 3 * π] := by
  have h1 := congrArg Subtype.val hp
  rw [coe_eightLoop, coe_eightLoop, euclidean_two_eq_iff] at h1
  have hs : sin (2 * π * t₁) = sin (2 * π * t₂) := by linarith [h1.1]
  have h3 : sin (2 * π * t₁) * (cos (2 * π * t₁) - cos (2 * π * t₂)) = 0 := by
    have := h1.2
    rw [← hs] at this
    linarith
  have h0 : sin (2 * π * t₁) = 0 := (mul_eq_zero.1 h3).resolve_right (by linarith)
  have h0' : sin (2 * π * t₂) = 0 := hs ▸ h0
  have ha := sin_sq_add_cos_sq (2 * π * t₁)
  have hb := sin_sq_add_cos_sq (2 * π * t₂)
  rw [h0] at ha
  rw [h0'] at hb
  have ha' : (cos (2 * π * t₁) - 1) * (cos (2 * π * t₁) + 1) = 0 := by nlinarith
  have hb' : (cos (2 * π * t₂) - 1) * (cos (2 * π * t₂) + 1) = 0 := by nlinarith
  have hc1 : cos (2 * π * t₁) = 1 := by
    rcases mul_eq_zero.1 ha' with h | h
    · linarith
    · rcases mul_eq_zero.1 hb' with h' | h' <;> linarith
  have hc2 : cos (2 * π * t₂) = -1 := by
    rcases mul_eq_zero.1 hb' with h | h
    · linarith
    · linarith
  rw [hu.unique (hasDerivAt_eightLoop t₁), hv.unique (hasDerivAt_eightLoop t₂), h0, h0', hc1, hc2,
    euclidean_two_eq_iff, euclidean_two_eq_iff]
  exact ⟨⟨by ring, by ring⟩, by ring, by ring⟩

/-- Every crossing of the diagram of the knot `γ` is positive: whenever two points of the knot
lie over the same point of the disc, the velocity of the projection of the upper branch followed
by the velocity of the projection of the lower branch is a positively oriented basis of the
plane.  By `eightLoop_crossing` there is such a crossing, so that the diagram of `γ` has writhe
`1`.  At a positive crossing the smoothing that respects the direction of travel, which here
cuts the curve into its two lobes, is the one with coefficient `A` in the skein relation. -/
theorem eightLoop_crossing_sign {t₁ t₂ : ℝ} {u v : EuclideanSpace ℝ (Fin 2)}
    (hp : (eightLoop (t₁, 0)).1 = (eightLoop (t₂, 0)).1)
    (hh : (eightLoop (t₂, 0)).2 < (eightLoop (t₁, 0)).2)
    (hu : HasDerivAt (fun t : ℝ => ((eightLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) u t₁)
    (hv : HasDerivAt (fun t : ℝ => ((eightLoop (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) v t₂) :
    0 < u 0 * v 1 - u 1 * v 0 := by
  rw [eightLoop_snd, eightLoop_snd] at hh
  obtain ⟨rfl, rfl⟩ := eight_velocities_of_crossing hp (by linarith) hu hv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [pi_pos]

/-- The band `eightLoop` is a family of bands with one member, so that the set it sweeps out is
a framed knot in the thickened disc, although the curve under it has a double point. -/
theorem isBandFamily_eightLoop :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => eightLoop := by
  refine isBandFamily_of_planeCurve
    (c := fun t => !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)])
    (h := fun t => cos (2 * π * t)) (fun _ => eight_mem_interior_twicePuncturedDisc _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop)) (by fun_prop) (fun t => ?_)
    (fun t => ?_) hasDerivAt_eight eight_velocity_ne_zero (fun t t' heq => ?_)
  · simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · simp only [mul_add, mul_one, cos_add_two_pi]
  · rcases eight_separated heq with hk | h2
    · exact Or.inl hk
    · right
      rw [h2]
      norm_num

/-- The half-turn of the disc about its centre carries the curve under the band `eightLoop` to
itself, reversing its direction. -/
theorem coe_eightLoop_neg (t s : ℝ) :
    ((eightLoop (-t, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      -((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) := by
  rw [coe_eightLoop, coe_eightLoop, mul_neg, sin_neg, cos_neg, neg_euclidean_two,
    euclidean_two_eq_iff]
  exact ⟨by ring, by ring⟩

/-- The half-turn of the disc about its centre carries the knot `γ` to itself: the heights at
the parameters `t` and `-t` agree. -/
theorem eightLoop_neg_snd (t s : ℝ) : (eightLoop (-t, s)).2 = (eightLoop (t, s)).2 := by
  rw [eightLoop_snd, eightLoop_snd, mul_neg, cos_neg]

/-- The reflection of the disc in the vertical axis carries the curve under the band `eightLoop`
to itself, shifting the parameter by half a period. -/
theorem coe_eightLoop_add_half (t s : ℝ) :
    ((eightLoop (t + 1 / 2, s)).1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[-((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0,
        ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1] := by
  have h : 2 * π * (t + 1 / 2) = 2 * π * t + π := by ring
  rw [coe_eightLoop, coe_eightLoop, h, sin_add_pi, cos_add_pi, euclidean_two_eq_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by ring, by ring⟩

/-! ### The figure-eight knot `γ̄` -/

/-- The knots `γ` and `γ̄` have the same diagram apart from the crossing: the bands lie over the
same curve. -/
theorem eightLoopBar_fst (t s : ℝ) : (eightLoopBar (t, s)).1 = (eightLoop (t, s)).1 :=
  rfl

/-- Over the point of parameter `t`, the band `eightLoopBar` lies between the heights
`-cos 2πt - 1 / 4` and `-cos 2πt + 1 / 4`, the second parameter running upwards. -/
theorem eightLoopBar_snd (t s : ℝ) : (eightLoopBar (t, s)).2 = -cos (2 * π * t) + s / 4 := by
  simp only [eightLoopBar, verticalBand, angle]
  ring

/-- The band `eightLoopBar` has period `1` in its first parameter. -/
theorem eightLoopBar_add_one (t s : ℝ) : eightLoopBar (t + 1, s) = eightLoopBar (t, s) := by
  simp only [eightLoopBar, eightCurve, verticalBand, angle, mul_add, mul_one,
    cos_add_two_pi, sin_add_two_pi]

/-- The crossing of the knot `γ̄`: over the centre of the disc, the branch through `t = 1 / 2`,
which rises from the lower right to the upper left, is at height `1`, and the branch through
`t = 0` is at height `-1`. -/
theorem eightLoopBar_crossing :
    (eightLoopBar (0, 0)).1 = (eightLoopBar (1 / 2, 0)).1 ∧ (eightLoopBar (0, 0)).2 = -1 ∧
      (eightLoopBar (1 / 2, 0)).2 = 1 := by
  have h2 : 2 * π * (1 / 2) = π := by ring
  refine ⟨Subtype.ext ?_, ?_, ?_⟩
  · rw [eightLoopBar_fst, eightLoopBar_fst, (eightLoop_double_point 0).1,
      (eightLoop_double_point 0).2]
  · rw [eightLoopBar_snd, mul_zero, cos_zero]
    norm_num
  · rw [eightLoopBar_snd, h2, cos_pi]
    norm_num

/-- Every crossing of the diagram of the knot `γ̄` is negative: whenever two points of the knot
lie over the same point of the disc, the velocity of the projection of the upper branch followed
by the velocity of the projection of the lower branch is a negatively oriented basis of the
plane.  By `eightLoopBar_crossing` there is such a crossing, so that the diagram of `γ̄` has
writhe `-1`.  At a negative crossing the smoothing that respects the direction of travel, which
here cuts the curve into its two lobes, is the one with coefficient `A⁻¹` in the skein
relation. -/
theorem eightLoopBar_crossing_sign {t₁ t₂ : ℝ} {u v : EuclideanSpace ℝ (Fin 2)}
    (hp : (eightLoopBar (t₁, 0)).1 = (eightLoopBar (t₂, 0)).1)
    (hh : (eightLoopBar (t₂, 0)).2 < (eightLoopBar (t₁, 0)).2)
    (hu : HasDerivAt (fun t : ℝ => ((eightLoopBar (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) u t₁)
    (hv : HasDerivAt (fun t : ℝ => ((eightLoopBar (t, 0)).1 : EuclideanSpace ℝ (Fin 2))) v t₂) :
    u 0 * v 1 - u 1 * v 0 < 0 := by
  rw [eightLoopBar_snd, eightLoopBar_snd] at hh
  obtain ⟨rfl, rfl⟩ := eight_velocities_of_crossing (t₁ := t₂) (t₂ := t₁) hp.symm (by linarith)
    hv hu
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [pi_pos]

/-- The knot `γ̄` is the mirror image of the knot `γ` in the plane of height `0`. -/
theorem eightLoopBar_eq_mirror (t s : ℝ) :
    eightLoopBar (t, s) = ((eightLoop (t, -s)).1, -(eightLoop (t, -s)).2) := by
  refine Prod.ext rfl ?_
  simp only [eightLoop, eightLoopBar, verticalBand]
  ring

/-- The reflection of the disc in the vertical axis carries the knot `γ` to the knot `γ̄`: the
height of `γ` at the parameter `t + 1 / 2`, whose point is the mirror image of the point of
parameter `t`, is the height of `γ̄` at the parameter `t`. -/
theorem eightLoop_add_half_snd (t s : ℝ) :
    (eightLoop (t + 1 / 2, s)).2 = (eightLoopBar (t, s)).2 := by
  have h : 2 * π * (t + 1 / 2) = 2 * π * t + π := by ring
  rw [eightLoop_snd, eightLoopBar_snd, h, cos_add_pi]

/-- The band `eightLoopBar` is a family of bands with one member, so that the set it sweeps out
is a framed knot in the thickened disc. -/
theorem isBandFamily_eightLoopBar :
    IsBandFamily (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => eightLoopBar := by
  refine isBandFamily_of_planeCurve
    (c := fun t => !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)])
    (h := fun t => -cos (2 * π * t)) (fun _ => eight_mem_interior_twicePuncturedDisc _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop)) (by fun_prop) (fun t => ?_)
    (fun t => ?_) hasDerivAt_eight eight_velocity_ne_zero (fun t t' heq => ?_)
  · simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi]
  · simp only [mul_add, mul_one, cos_add_two_pi]
  · rcases eight_separated heq with hk | h2
    · exact Or.inl hk
    · right
      have h3 : -cos (2 * π * t) - -cos (2 * π * t') = -(cos (2 * π * t) - cos (2 * π * t')) := by
        ring
      rw [h3, abs_neg, h2]
      norm_num

/-! ### The loops in the skein algebra of the twice-punctured disc -/

section Algebra

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The polynomial `P` threaded along the framed knot swept out by the band `b`, in the skein
algebra of the twice-punctured disc with parameter `A`: an abbreviation for the longer formulas
below. -/
noncomputable abbrev threadLoop (P : Polynomial R)
    (b : ℝ × ℝ → Opens.interior twicePuncturedDisc × ℝ) :
    SkeinModule (thickenedOrientation orientation) R A :=
  threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => b

/-- The property that makes the vertical framing the framing of the curves of the surface:
threading a polynomial along the vertically framed knot of height `0` over a simple closed plane
curve in the interior of the twice-punctured disc is evaluating the polynomial, in the skein
algebra of the disc, at the class of the curve. -/
theorem thread_verticalKnot_planeCurve {c c' : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hmem : ∀ t, c t ∈ Opens.interior twicePuncturedDisc) (hc : ContDiff ℝ ∞ c)
    (hcp : Function.Periodic c 1) (hd : ∀ t, HasDerivAt c (c' t) t) (hne : ∀ t, c' t ≠ 0)
    (hinj : ∀ t t', c t = c t' → ∃ k : ℤ, t' = t + k) (p : Polynomial R) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p)
        (fun _ => verticalBand (fun t => toDisc (c t)) (fun _ => 0) (1 / 4)) =
      Polynomial.aeval (curveClass orientation R A (Subtype.val ⁻¹' range c)) p :=
  thread_toDisc_planeCurve A hmem hc hcp hd hne hinj p

/-- Threading a polynomial along the loop `x₁` is evaluating it, in the skein algebra of the
twice-punctured disc, at the class of the circle of radius `5 / 4` about the centre of the first
hole: `T_N(x₁)` is the polynomial `T_N` of the element `x₁` of the algebra. -/
theorem thread_firstLoop (p : Polynomial R) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) (fun _ => firstLoop) =
      Polynomial.aeval (curveClass orientation R A
        (Subtype.val ⁻¹' Metric.sphere (!₂[-2, 0] : EuclideanSpace ℝ (Fin 2)) (5 / 4))) p := by
  have h := thread_toDisc_planeCurve A
    (c := fun t => !₂[-2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)])
    (c' := fun t =>
      !₂[5 / 4 * (-sin (2 * π * t) * (2 * π)), 5 / 4 * (cos (2 * π * t) * (2 * π))])
    (fun _ => circle_neg_two_mem_interior_twicePuncturedDisc _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop))
    (fun t => by simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi])
    (fun t => hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul (5 / 4)).const_add (-2))
      ((hasDerivAt_two_pi_mul t).sin.const_mul (5 / 4)))
    (circle_velocity_ne_zero (by norm_num))
    (fun t t' heq => by
      rw [euclidean_two_eq_iff] at heq
      exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith [heq.1]) (by linarith [heq.2])) p
  rw [← range_firstLoop, funext fun t => coe_firstLoop t 0]
  exact h

/-- Threading a polynomial along the loop `x₂` is evaluating it, in the skein algebra of the
twice-punctured disc, at the class of the circle of radius `5 / 4` about the centre of the
second hole. -/
theorem thread_secondLoop (p : Polynomial R) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) (fun _ => secondLoop) =
      Polynomial.aeval (curveClass orientation R A
        (Subtype.val ⁻¹' Metric.sphere (!₂[2, 0] : EuclideanSpace ℝ (Fin 2)) (5 / 4))) p := by
  have h := thread_toDisc_planeCurve A
    (c := fun t => !₂[2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)])
    (c' := fun t =>
      !₂[5 / 4 * (-sin (2 * π * t) * (2 * π)), 5 / 4 * (cos (2 * π * t) * (2 * π))])
    (fun _ => circle_two_mem_interior_twicePuncturedDisc _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop))
    (fun t => by simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi])
    (fun t => hasDerivAt_euclidean_two
      (((hasDerivAt_two_pi_mul t).cos.const_mul (5 / 4)).const_add 2)
      ((hasDerivAt_two_pi_mul t).sin.const_mul (5 / 4)))
    (circle_velocity_ne_zero (by norm_num))
    (fun t t' heq => by
      rw [euclidean_two_eq_iff] at heq
      exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith [heq.1]) (by linarith [heq.2])) p
  rw [← range_secondLoop, funext fun t => coe_secondLoop t 0]
  exact h

/-- Threading a polynomial along the loop `y` is evaluating it, in the skein algebra of the
twice-punctured disc, at the class of the circle of radius `15 / 4` about the centre of the
disc. -/
theorem thread_outerLoop (p : Polynomial R) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => p) (fun _ => outerLoop) =
      Polynomial.aeval (curveClass orientation R A
        (Subtype.val ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (15 / 4))) p := by
  have h := thread_toDisc_planeCurve A
    (c := fun t => !₂[15 / 4 * cos (2 * π * t), 15 / 4 * sin (2 * π * t)])
    (c' := fun t =>
      !₂[15 / 4 * (-sin (2 * π * t) * (2 * π)), 15 / 4 * (cos (2 * π * t) * (2 * π))])
    (fun _ => circle_zero_mem_interior_twicePuncturedDisc _)
    (contDiff_euclidean_two (by fun_prop) (by fun_prop))
    (fun t => by simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi])
    (fun t => hasDerivAt_euclidean_two
      ((hasDerivAt_two_pi_mul t).cos.const_mul (15 / 4))
      ((hasDerivAt_two_pi_mul t).sin.const_mul (15 / 4)))
    (circle_velocity_ne_zero (by norm_num))
    (fun t t' heq => by
      rw [euclidean_two_eq_iff] at heq
      exact exists_int_eq_add_of_cos_eq_of_sin_eq (by linarith [heq.1]) (by linarith [heq.2])) p
  rw [← range_outerLoop, funext fun t => coe_outerLoop t 0]
  exact h

/-- The generators `x₁` and `x₂` of the skein algebra of the twice-punctured disc commute, and
so do all polynomials threaded along them. -/
theorem commute_thread_firstLoop_secondLoop (P Q : Polynomial R) :
    Commute (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => firstLoop)
      (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => Q) fun _ => secondLoop) :=
  commute_thread_of_fst_ne orientation A _ _ fun _ p _ q => firstLoop_fst_ne_secondLoop_fst p q

/-- The generators `x₁` and `y` of the skein algebra of the twice-punctured disc commute, and so
do all polynomials threaded along them. -/
theorem commute_thread_firstLoop_outerLoop (P Q : Polynomial R) :
    Commute (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => firstLoop)
      (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => Q) fun _ => outerLoop) :=
  commute_thread_of_fst_ne orientation A _ _ fun _ p _ q => firstLoop_fst_ne_outerLoop_fst p q

/-- The generators `x₂` and `y` of the skein algebra of the twice-punctured disc commute, and so
do all polynomials threaded along them. -/
theorem commute_thread_secondLoop_outerLoop (P Q : Polynomial R) :
    Commute (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => secondLoop)
      (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => Q) fun _ => outerLoop) :=
  commute_thread_of_fst_ne orientation A _ _ fun _ p _ q => secondLoop_fst_ne_outerLoop_fst p q

/-- The automorphism of the skein algebra induced by the half-turn of the disc about its centre
exchanges the loops around the two holes: it sends every polynomial threaded along `x₁` to the
same polynomial threaded along `x₂`. -/
theorem map_halfTurn_thread_firstLoop (P : Polynomial R) :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (Prod.map halfTurn id)
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => firstLoop) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => secondLoop := by
  refine SkeinModule.map_prodMap_id_thread_of_reparam A halfTurn.contMDiff halfTurn.injective
    preserves_halfTurn _ isBandFamily_firstLoop isBandFamily_secondLoop
    (τ := fun s => s + 1 / 2) (fun s => ⟨s - 1 / 2, by ring⟩) fun _ s t => ?_
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact (coe_secondLoop_add_half s t).symm
  · change (firstLoop (s, t)).2 = (secondLoop (s + 1 / 2, t)).2
    rw [firstLoop_snd, secondLoop_snd]

/-- The automorphism of the skein algebra induced by the half-turn of the disc about its centre
sends every polynomial threaded along `x₂` to the same polynomial threaded along `x₁`. -/
theorem map_halfTurn_thread_secondLoop (P : Polynomial R) :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (Prod.map halfTurn id)
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => secondLoop) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => firstLoop := by
  refine SkeinModule.map_prodMap_id_thread_of_reparam A halfTurn.contMDiff halfTurn.injective
    preserves_halfTurn _ isBandFamily_secondLoop isBandFamily_firstLoop
    (τ := fun s => s + 1 / 2) (fun s => ⟨s - 1 / 2, by ring⟩) fun _ s t => ?_
  refine Prod.ext (Subtype.ext ?_) ?_
  · have h : 2 * π * (s + 1 / 2) = 2 * π * s + π := by ring
    change -((secondLoop (s, t)).1 : EuclideanSpace ℝ (Fin 2)) = ((firstLoop (s + 1 / 2, t)).1 : _)
    rw [coe_secondLoop, coe_firstLoop, h, cos_add_pi, sin_add_pi, neg_euclidean_two,
      euclidean_two_eq_iff]
    exact ⟨by ring, by ring⟩
  · change (secondLoop (s, t)).2 = (firstLoop (s + 1 / 2, t)).2
    rw [firstLoop_snd, secondLoop_snd]

/-- The automorphism of the skein algebra induced by the half-turn of the disc about its centre
fixes the loop around both holes: it sends every polynomial threaded along `y` to itself. -/
theorem map_halfTurn_thread_outerLoop (P : Polynomial R) :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (Prod.map halfTurn id)
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => outerLoop) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => outerLoop := by
  refine SkeinModule.map_prodMap_id_thread_of_reparam A halfTurn.contMDiff halfTurn.injective
    preserves_halfTurn _ isBandFamily_outerLoop isBandFamily_outerLoop
    (τ := fun s => s + 1 / 2) (fun s => ⟨s - 1 / 2, by ring⟩) fun _ s t => ?_
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact (coe_outerLoop_add_half s t).symm
  · change (outerLoop (s, t)).2 = (outerLoop (s + 1 / 2, t)).2
    rw [outerLoop_snd, outerLoop_snd]

/-- The automorphism of the skein algebra induced by the half-turn of the disc about its centre
fixes the figure-eight knot `γ`: it sends every polynomial threaded along `γ` to itself. -/
theorem map_halfTurn_thread_eightLoop (P : Polynomial R) :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (Prod.map halfTurn id)
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => eightLoop) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => eightLoop := by
  refine SkeinModule.map_prodMap_id_thread_of_reparam A halfTurn.contMDiff halfTurn.injective
    preserves_halfTurn _ isBandFamily_eightLoop isBandFamily_eightLoop
    (τ := fun s => -s) (fun s => ⟨-s, neg_neg s⟩) fun _ s t => ?_
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact (coe_eightLoop_neg s t).symm
  · exact (eightLoop_neg_snd s t).symm

/-- The automorphism of the skein algebra induced by the half-turn of the disc about its centre
fixes the figure-eight knot `γ̄`: it sends every polynomial threaded along `γ̄` to itself. -/
theorem map_halfTurn_thread_eightLoopBar (P : Polynomial R) :
    SkeinModule.map (thickenedOrientation orientation) (thickenedOrientation orientation) R A
        (Prod.map halfTurn id)
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P)
          fun _ => eightLoopBar) =
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => eightLoopBar := by
  refine SkeinModule.map_prodMap_id_thread_of_reparam A halfTurn.contMDiff halfTurn.injective
    preserves_halfTurn _ isBandFamily_eightLoopBar isBandFamily_eightLoopBar
    (τ := fun s => -s) (fun s => ⟨-s, neg_neg s⟩) fun _ s t => ?_
  refine Prod.ext (Subtype.ext ?_) ?_
  · change -((eightLoopBar (s, t)).1 : EuclideanSpace ℝ (Fin 2)) = ((eightLoopBar (-s, t)).1 : _)
    rw [eightLoopBar_fst, eightLoopBar_fst]
    exact (coe_eightLoop_neg s t).symm
  · change (eightLoopBar (s, t)).2 = (eightLoopBar (-s, t)).2
    rw [eightLoopBar_snd, eightLoopBar_snd, mul_neg, cos_neg]

/-! ### The mirror image in the height -/

/-- The reflection of the thickened disc in the plane of height `0` carries the knot `γ` to the
knot `γ̄`.  It reverses the orientation, so the mirror map it induces goes from the skein algebra
with parameter `A` to the skein algebra with parameter `A⁻¹`: it sends every polynomial threaded
along `γ` at `A` to the same polynomial threaded along `γ̄` at `A⁻¹`.  This is the remark of Lê
that `T_N(γ̄)` is `T_N(γ)` with `t` replaced by `t⁻¹`. -/
theorem mirror_thread_eightLoop (P : Polynomial R) :
    SkeinAlgebra.mirror orientation R A
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => eightLoop) =
      threadFamily (thickenedOrientation orientation) A⁻¹ (fun _ : Fin 1 => P) fun _ => eightLoopBar := by
  refine SkeinAlgebra.mirror_thread_of_reflect A _ isBandFamily_eightLoop isBandFamily_eightLoopBar
    (τ := id) Function.surjective_id fun _ s t => ?_
  refine Prod.ext rfl ?_
  change -(eightLoop (s, t)).2 = (eightLoopBar (s, -t)).2
  rw [eightLoop_snd, eightLoopBar_snd]
  ring

/-- The mirror map sends every polynomial threaded along `γ̄` at `A` to the same polynomial
threaded along `γ` at `A⁻¹`. -/
theorem mirror_thread_eightLoopBar (P : Polynomial R) :
    SkeinAlgebra.mirror orientation R A
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => eightLoopBar) =
      threadFamily (thickenedOrientation orientation) A⁻¹ (fun _ : Fin 1 => P) fun _ => eightLoop := by
  refine SkeinAlgebra.mirror_thread_of_reflect A _ isBandFamily_eightLoopBar isBandFamily_eightLoop
    (τ := id) Function.surjective_id fun _ s t => ?_
  refine Prod.ext rfl ?_
  change -(eightLoopBar (s, t)).2 = (eightLoop (s, -t)).2
  rw [eightLoop_snd, eightLoopBar_snd]
  ring

/-- The mirror map fixes the loop `x₁`: it sends every polynomial threaded along `x₁` at `A` to
the same polynomial threaded along `x₁` at `A⁻¹`. -/
theorem mirror_thread_firstLoop (P : Polynomial R) :
    SkeinAlgebra.mirror orientation R A
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => firstLoop) =
      threadFamily (thickenedOrientation orientation) A⁻¹ (fun _ : Fin 1 => P) fun _ => firstLoop := by
  refine SkeinAlgebra.mirror_thread_of_reflect A _ isBandFamily_firstLoop isBandFamily_firstLoop
    (τ := id) Function.surjective_id fun _ s t => ?_
  refine Prod.ext rfl ?_
  change -(firstLoop (s, t)).2 = (firstLoop (s, -t)).2
  rw [firstLoop_snd, firstLoop_snd]
  ring

/-- The mirror map fixes the loop `x₂`. -/
theorem mirror_thread_secondLoop (P : Polynomial R) :
    SkeinAlgebra.mirror orientation R A
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => secondLoop) =
      threadFamily (thickenedOrientation orientation) A⁻¹ (fun _ : Fin 1 => P) fun _ => secondLoop := by
  refine SkeinAlgebra.mirror_thread_of_reflect A _ isBandFamily_secondLoop isBandFamily_secondLoop
    (τ := id) Function.surjective_id fun _ s t => ?_
  refine Prod.ext rfl ?_
  change -(secondLoop (s, t)).2 = (secondLoop (s, -t)).2
  rw [secondLoop_snd, secondLoop_snd]
  ring

/-- The mirror map fixes the loop `y`. -/
theorem mirror_thread_outerLoop (P : Polynomial R) :
    SkeinAlgebra.mirror orientation R A
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => P) fun _ => outerLoop) =
      threadFamily (thickenedOrientation orientation) A⁻¹ (fun _ : Fin 1 => P) fun _ => outerLoop := by
  refine SkeinAlgebra.mirror_thread_of_reflect A _ isBandFamily_outerLoop isBandFamily_outerLoop
    (τ := id) Function.surjective_id fun _ s t => ?_
  refine Prod.ext rfl ?_
  change -(outerLoop (s, t)).2 = (outerLoop (s, -t)).2
  rw [outerLoop_snd, outerLoop_snd]
  ring

/-- The mirror image of a product-to-sum formula: if a polynomial threaded along `γ` is the
combination `c P(y) + d P(x₁) P(x₂)` in the skein algebra with parameter `A`, then the same
polynomial threaded along `γ̄` is the combination with the same coefficients in the skein algebra
with the inverse parameter. -/
theorem thread_eightLoopBar_of_thread_eightLoop {A B : Rˣ} (hAB : A * B = 1) (P : Polynomial R)
    (c d : R)
    (h : threadLoop A P eightLoop =
      c • threadLoop A P outerLoop + d • (threadLoop A P firstLoop * threadLoop A P secondLoop)) :
    threadLoop B P eightLoopBar =
      c • threadLoop B P outerLoop +
        d • (threadLoop B P firstLoop * threadLoop B P secondLoop) := by
  obtain rfl : B = A⁻¹ := eq_inv_of_mul_eq_one_right hAB
  unfold threadLoop at h ⊢
  have h' := congrArg (SkeinAlgebra.mirror orientation R A) h
  rw [mirror_thread_eightLoop, map_add, map_smul, map_smul, SkeinAlgebra.mirror_mul,
    mirror_thread_outerLoop, mirror_thread_firstLoop, mirror_thread_secondLoop] at h'
  rw [h', (commute_thread_firstLoop_secondLoop A⁻¹ P P).eq]

/-- Formulas (19) and (20) for `N = 1` hold in the skein algebra of the twice-punctured disc, at
every parameter `ξ`: `γ = ξ⁻¹ y + ξ x₁ x₂` and `γ̄ = ξ y + ξ⁻¹ x₁ x₂`.  The lobes of the two
diagrams therefore give the classes of the loops around the holes, and the other smoothing that
of the loop around both. -/
theorem chebyshev_one_eightLoop (ξ : ℂˣ) :
    threadLoop ξ (Polynomial.Chebyshev.C ℂ 1) eightLoop =
        (ξ : ℂ)⁻¹ • threadLoop ξ (Polynomial.Chebyshev.C ℂ 1) outerLoop +
          (ξ : ℂ) • (threadLoop ξ (Polynomial.Chebyshev.C ℂ 1) firstLoop *
            threadLoop ξ (Polynomial.Chebyshev.C ℂ 1) secondLoop) ∧
      threadLoop ξ (Polynomial.Chebyshev.C ℂ 1) eightLoopBar =
        (ξ : ℂ) • threadLoop ξ (Polynomial.Chebyshev.C ℂ 1) outerLoop +
          (ξ : ℂ)⁻¹ • (threadLoop ξ (Polynomial.Chebyshev.C ℂ 1) firstLoop *
            threadLoop ξ (Polynomial.Chebyshev.C ℂ 1) secondLoop) := by
  rw [Polynomial.Chebyshev.C_one, ← Units.val_inv_eq_inv_val]
  exact ⟨thread_X_eightLoop ξ, thread_X_eightLoopBar ξ⟩

/-- Each lobe goes around its hole: the curve meets the line through the centres of the holes
at points outside both holes and beyond them, on either side, and apart from these only at the
centre of the disc, on the segment between the holes. -/
theorem eightLoop_lobes_enclose_holes :
    (∀ t s : ℝ, ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0 →
      ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = 0 ∨
        3 < |((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0|) ∧
      (∃ t s : ℝ, ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0 ∧
        3 < ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0) ∧
      ∃ t s : ℝ, ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0 ∧
        ((eightLoop (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 < -3 := by
  refine ⟨fun t s h => ?_, ⟨1 / 4, 0, ?_⟩, ⟨3 / 4, 0, ?_⟩⟩
  · rcases eightLoop_axis h with h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr (by rw [h0]; norm_num)
    · exact Or.inr (by rw [h0]; norm_num)
  · rw [eightLoop_values.1]; norm_num
  · rw [eightLoop_values.2]; norm_num

/-- The same for `γ̄`, whose band lies over the same curve. -/
theorem eightLoopBar_lobes_enclose_holes :
    (∀ t s : ℝ, ((eightLoopBar (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0 →
      ((eightLoopBar (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 = 0 ∨
        3 < |((eightLoopBar (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0|) ∧
      (∃ t s : ℝ, ((eightLoopBar (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0 ∧
        3 < ((eightLoopBar (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0) ∧
      ∃ t s : ℝ, ((eightLoopBar (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 1 = 0 ∧
        ((eightLoopBar (t, s)).1 : EuclideanSpace ℝ (Fin 2)) 0 < -3 := by
  simpa only [eightLoopBar_fst] using eightLoop_lobes_enclose_holes

/-- The two formulas of the product-to-sum formula for Chebyshev-threaded curves are mirror
images of each other: if formula (19), for the knot `γ`, holds for every `ξ` such that `ξ ^ 4` is
a primitive `N`-th root of unity, then so does formula (20), for the knot `γ̄`. -/
theorem chebyshev_eightLoopBar_of_chebyshev_eightLoop (N : ℕ)
    (h : ∀ ξ : ℂˣ, IsPrimitiveRoot ((ξ : ℂ) ^ 4) N →
      threadLoop ξ (Polynomial.Chebyshev.C ℂ N) eightLoop =
        (ξ : ℂ) ^ (-(N : ℤ) ^ 2) • threadLoop ξ (Polynomial.Chebyshev.C ℂ N) outerLoop +
          (ξ : ℂ) ^ ((N : ℤ) ^ 2) • (threadLoop ξ (Polynomial.Chebyshev.C ℂ N) firstLoop *
            threadLoop ξ (Polynomial.Chebyshev.C ℂ N) secondLoop))
    (ξ : ℂˣ) (hξ : IsPrimitiveRoot ((ξ : ℂ) ^ 4) N) :
    threadLoop ξ (Polynomial.Chebyshev.C ℂ N) eightLoopBar =
      (ξ : ℂ) ^ ((N : ℤ) ^ 2) • threadLoop ξ (Polynomial.Chebyshev.C ℂ N) outerLoop +
        (ξ : ℂ) ^ (-(N : ℤ) ^ 2) • (threadLoop ξ (Polynomial.Chebyshev.C ℂ N) firstLoop *
          threadLoop ξ (Polynomial.Chebyshev.C ℂ N) secondLoop) := by
  have hinv : IsPrimitiveRoot (((ξ⁻¹ : ℂˣ) : ℂ) ^ 4) N := by
    have h1 : ((ξ⁻¹ : ℂˣ) : ℂ) ^ 4 = ((ξ : ℂ) ^ 4)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, inv_pow]
    rw [h1]
    exact hξ.inv
  have h2 := thread_eightLoopBar_of_thread_eightLoop (inv_mul_cancel ξ) _ _ _ (h ξ⁻¹ hinv)
  have e1 : ((ξ⁻¹ : ℂˣ) : ℂ) ^ (-(N : ℤ) ^ 2) = (ξ : ℂ) ^ ((N : ℤ) ^ 2) := by
    rw [Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg, neg_neg]
  have e2 : ((ξ⁻¹ : ℂˣ) : ℂ) ^ ((N : ℤ) ^ 2) = (ξ : ℂ) ^ (-(N : ℤ) ^ 2) := by
    rw [Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg]
  rw [e1, e2] at h2
  exact h2

end Algebra

/-! ### The loops in Euclidean 3-space and the linking functional -/

section Space

open Polynomial

/-- The knot `γ` in `ℝ³`: the inclusion of the thickened disc in `ℝ³` sends the point of
parameters `(t, s)` of the band of `γ` to
`(10 / 3 sin 2πt, 10 / 3 sin 2πt cos 2πt, cos 2πt + s / 4)`. -/
theorem toSpace_eightLoop (t s : ℝ) :
    toSpace (eightLoop (t, s)) =
      !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t),
        cos (2 * π * t) + s / 4] := by
  refine Knot.coords3_injective ?_
  rw [coords3_toSpace, coe_eightLoop, eightLoop_snd]
  simp [Knot.coords3_apply]

/-- The knot `γ̄` in `ℝ³`: the inclusion of the thickened disc in `ℝ³` sends the point of
parameters `(t, s)` of the band of `γ̄` to
`(10 / 3 sin 2πt, 10 / 3 sin 2πt cos 2πt, -cos 2πt + s / 4)`. -/
theorem toSpace_eightLoopBar (t s : ℝ) :
    toSpace (eightLoopBar (t, s)) =
      !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t),
        -cos (2 * π * t) + s / 4] := by
  refine Knot.coords3_injective ?_
  rw [coords3_toSpace, eightLoopBar_fst, coe_eightLoop, eightLoopBar_snd]
  simp [Knot.coords3_apply]

/-- **The vertical framing counts the crossings of the diagram.**  In `ℝ³`, which contains the
thickened disc as the open set over the disc, take the knot with the vertical framing over the
figure-eight curve at the heights `ε cos 2πt`, `ε = ±1`: at the double point the branch of
velocity `(1, 1)` passes over the branch of velocity `(-1, 1)` for `ε = 1`, a positive crossing,
and under it for `ε = -1`, a negative one.  Its band has framing integral `4πε`: the two edges of
the band have linking number `ε`, the writhe of the diagram.  So the framing number of a knot
with the vertical framing is read off from the heights at the double points of its projection,
and exchanging the upper and the lower branch changes it. -/
theorem framingIntegral_verticalKnot_eight {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    framingIntegral (fun _ : Fin 1 => fun p => toSpace (verticalBand
      (fun t => toDisc !₂[10 / 3 * sin (2 * π * t), 10 / 3 * sin (2 * π * t) * cos (2 * π * t)])
      (fun t => ε * cos (2 * π * t)) (1 / 4) p)) = 4 * π * ε :=
  framingIntegral_eight hε fun t s => by
    rw [coords3_toSpace]
    simp only [verticalBand, coe_toDisc (eight_mem_interior_twicePuncturedDisc _)]
    simp
    ring

/-- In `ℝ³`, which contains the thickened disc as the open set over the disc, the band of the
knot `γ` has framing integral `4π`: its two edges have linking number `+1`, the sign of the
crossing of the diagram.  The knot `γ` is an unknot of `ℝ³` with framing `+1`. -/
theorem framingIntegral_eightLoop :
    framingIntegral (fun _ : Fin 1 => fun p => toSpace (eightLoop p)) = 4 * π := by
  have h := framingIntegral_eight (ε := 1) (Or.inl rfl) (b := fun p => toSpace (eightLoop p))
    fun t s => by
      rw [coords3_toSpace, coe_eightLoop, eightLoop_snd]
      simp
  rw [h, mul_one]

/-- In `ℝ³` the band of the knot `γ̄` has framing integral `-4π`: its two edges have linking
number `-1`.  The knot `γ̄` is an unknot of `ℝ³` with framing `-1`. -/
theorem framingIntegral_eightLoopBar :
    framingIntegral (fun _ : Fin 1 => fun p => toSpace (eightLoopBar p)) = -(4 * π) := by
  have h := framingIntegral_eight (ε := -1) (Or.inr rfl)
    (b := fun p => toSpace (eightLoopBar p)) fun t s => by
      rw [coords3_toSpace, eightLoopBar_fst, coe_eightLoop, eightLoopBar_snd]
      simp
  rw [h]
  ring

/-- In `ℝ³` the band of the loop `x₁` is untwisted: its framing integral is `0`, also after an
increasing change of the heights, as in the products of the skein algebra. -/
theorem framingIntegral_firstLoop {g : ℝ → ℝ} (hg : StrictMono g) :
    framingIntegral
      (fun _ : Fin 1 => fun p => toSpace ((firstLoop p).1, g (firstLoop p).2)) = 0 :=
  framingIntegral_toSpace_of_level (b := fun p => ((firstLoop p).1, g (firstLoop p).2))
    (c := fun t => !₂[-2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)])
    (l := g (-1 / 4)) (u := g (1 / 4)) (hg (by norm_num))
    ((contDiff_euclidean_two (by fun_prop) (by fun_prop)).of_le ENat.LEInfty.out)
    (fun t => by simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi])
    (fun t s => coe_firstLoop t s) (fun t => by simp only [firstLoop_snd])
    fun t => by simp only [firstLoop_snd]

/-- In `ℝ³` the band of the loop `x₂` is untwisted: its framing integral is `0`, also after an
increasing change of the heights. -/
theorem framingIntegral_secondLoop {g : ℝ → ℝ} (hg : StrictMono g) :
    framingIntegral
      (fun _ : Fin 1 => fun p => toSpace ((secondLoop p).1, g (secondLoop p).2)) = 0 :=
  framingIntegral_toSpace_of_level (b := fun p => ((secondLoop p).1, g (secondLoop p).2))
    (c := fun t => !₂[2 + 5 / 4 * cos (2 * π * t), 5 / 4 * sin (2 * π * t)])
    (l := g (-1 / 4)) (u := g (1 / 4)) (hg (by norm_num))
    ((contDiff_euclidean_two (by fun_prop) (by fun_prop)).of_le ENat.LEInfty.out)
    (fun t => by simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi])
    (fun t s => coe_secondLoop t s) (fun t => by simp only [secondLoop_snd])
    fun t => by simp only [secondLoop_snd]

/-- In `ℝ³` the band of the loop `y` is untwisted: its framing integral is `0`, also after an
increasing change of the heights. -/
theorem framingIntegral_outerLoop {g : ℝ → ℝ} (hg : StrictMono g) :
    framingIntegral
      (fun _ : Fin 1 => fun p => toSpace ((outerLoop p).1, g (outerLoop p).2)) = 0 :=
  framingIntegral_toSpace_of_level (b := fun p => ((outerLoop p).1, g (outerLoop p).2))
    (c := fun t => !₂[15 / 4 * cos (2 * π * t), 15 / 4 * sin (2 * π * t)])
    (l := g (-1 / 4)) (u := g (1 / 4)) (hg (by norm_num))
    ((contDiff_euclidean_two (by fun_prop) (by fun_prop)).of_le ENat.LEInfty.out)
    (fun t => by simp only [mul_add, mul_one, cos_add_two_pi, sin_add_two_pi])
    (fun t s => coe_outerLoop t s) (fun t => by simp only [outerLoop_snd])
    fun t => by simp only [outerLoop_snd]

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` on the skein algebra of the twice-punctured
disc: the homomorphism of skein modules induced by the inclusion of the thickened disc in `ℝ³`,
followed by the linking functional of `ℝ³`, which sends the class of a framed link with `c`
components and total self-linking number `σ` to `(-A² - A⁻²) ^ c * (-A³) ^ σ`. -/
noncomputable abbrev spaceLinking (hA : A ^ 12 = 1) :
    SkeinModule (thickenedOrientation orientation) R A →ₗ[R] R :=
  linkingFunctional R A hA ∘ₗ
    SkeinModule.map (thickenedOrientation orientation) (Manifold.Orientation.euclidean 3) R A
      toSpace

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `-A² - A⁻²` of an
untwisted unknot on the class of the loop `x₁`. -/
theorem linking_firstLoop (hA : A ^ 12 = 1) :
    spaceLinking A hA (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
      fun _ => firstLoop) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
  rw [spaceLinking, LinearMap.comp_apply,
    linkingFunctional_map_toSpace_thread_X R A hA isBandFamily_firstLoop (z := 0)
    (by rw [Int.cast_zero, mul_zero]; exact framingIntegral_firstLoop (g := id) strictMono_id)]
  simp

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `-A² - A⁻²` of an
untwisted unknot on the class of the loop `x₂`. -/
theorem linking_secondLoop (hA : A ^ 12 = 1) :
    spaceLinking A hA (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
      fun _ => secondLoop) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
  rw [spaceLinking, LinearMap.comp_apply,
    linkingFunctional_map_toSpace_thread_X R A hA isBandFamily_secondLoop (z := 0)
    (by rw [Int.cast_zero, mul_zero]; exact framingIntegral_secondLoop (g := id) strictMono_id)]
  simp

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `-A² - A⁻²` of an
untwisted unknot on the class of the loop `y`. -/
theorem linking_outerLoop (hA : A ^ 12 = 1) :
    spaceLinking A hA (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
      fun _ => outerLoop) = -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 := by
  rw [spaceLinking, LinearMap.comp_apply,
    linkingFunctional_map_toSpace_thread_X R A hA isBandFamily_outerLoop (z := 0)
    (by rw [Int.cast_zero, mul_zero]; exact framingIntegral_outerLoop (g := id) strictMono_id)]
  simp

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `(-A² - A⁻²) ^ 2` of two
unlinked untwisted unknots on the product `x₁ x₂` of the skein algebra. -/
theorem linking_firstLoop_mul_secondLoop (hA : A ^ 12 = 1) :
    spaceLinking A hA
        (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            (fun _ => firstLoop) *
          threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
            fun _ => secondLoop) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ 2 := by
  rw [spaceLinking, LinearMap.comp_apply,
    linkingFunctional_map_toSpace_thread_X_mul_thread_X R A hA isBandFamily_firstLoop
      isBandFamily_secondLoop
    (z := 0) (z' := 0)
    (by
      rw [Int.cast_zero, mul_zero]
      exact framingIntegral_firstLoop (g := Height.up) Height.strictMono_up)
    (by
      rw [Int.cast_zero, mul_zero]
      exact framingIntegral_secondLoop (g := Height.down) Height.strictMono_down)]
  simp

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `(-A² - A⁻²) (-A³)` of an
unknot with framing `+1` on the class of the knot `γ`. -/
theorem linking_eightLoop (hA : A ^ 12 = 1) :
    spaceLinking A hA (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
      fun _ => eightLoop) = (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * -(A : R) ^ 3 := by
  have hv : ((1 : ℤ) : ZMod 4).val = 1 := by decide
  have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -(A : R) ^ 3 := by simp [linkingUnit]
  rw [spaceLinking, LinearMap.comp_apply,
    linkingFunctional_map_toSpace_thread_X R A hA isBandFamily_eightLoop (z := 1)
    (by rw [Int.cast_one, mul_one]; exact framingIntegral_eightLoop), hv, hκ, pow_one]

/-- For `A ^ 12 = 1`, the linking functional of `ℝ³` takes the value `(-A² - A⁻²) (-A⁻³)` of an
unknot with framing `-1` on the class of the knot `γ̄`. -/
theorem linking_eightLoopBar (hA : A ^ 12 = 1) :
    spaceLinking A hA (threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
      fun _ => eightLoopBar) =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * -((A⁻¹ : Rˣ) : R) ^ 3 := by
  have hv : ((-1 : ℤ) : ZMod 4).val = 3 := by decide
  have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -(A : R) ^ 3 := by simp [linkingUnit]
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hA12 : (A : R) ^ 12 = 1 := by rw [← Units.val_pow_eq_pow_val, hA, Units.val_one]
  rw [spaceLinking, LinearMap.comp_apply,
    linkingFunctional_map_toSpace_thread_X R A hA isBandFamily_eightLoopBar (z := -1)
    (by rw [Int.cast_neg, Int.cast_one, mul_neg, mul_one]; exact framingIntegral_eightLoopBar),
    hv, hκ]
  linear_combination
    (-(-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * ((A⁻¹ : Rˣ) : R) ^ 3) * hA12 +
      ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * (A : R) ^ 9 *
        (((A : R) * ((A⁻¹ : Rˣ) : R)) ^ 2 + (A : R) * ((A⁻¹ : Rˣ) : R) + 1)) * hab

/-- **The case `N = 1` of the formula for `γ`, after the linking functional.**  For
`A ^ 12 = 1` the linking functional of `ℝ³` takes the same value on the two sides of
`T₁(γ) = A⁻¹ T₁(y) + A T₁(x₁) T₁(x₂)`, which is the formula for `N = 1` and `ξ = A`.  This
checks the formula after a linear functional only, not in the skein algebra. -/
theorem linking_chebyshev_one_eightLoop (hA : A ^ 12 = 1) :
    spaceLinking A hA (threadLoop A (Chebyshev.C R 1) eightLoop) =
      spaceLinking A hA
        (((A⁻¹ : Rˣ) : R) • threadLoop A (Chebyshev.C R 1) outerLoop +
          (A : R) • (threadLoop A (Chebyshev.C R 1) firstLoop *
            threadLoop A (Chebyshev.C R 1) secondLoop)) := by
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  simp only [threadLoop, Chebyshev.C_one, map_add, map_smul, smul_eq_mul, linking_eightLoop,
    linking_outerLoop, linking_firstLoop_mul_secondLoop]
  linear_combination ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * ((A⁻¹ : Rˣ) : R)) * hab

/-- **The case `N = 1` of the formula for `γ̄`, after the linking functional.**  For
`A ^ 12 = 1` the linking functional of `ℝ³` takes the same value on the two sides of
`T₁(γ̄) = A T₁(y) + A⁻¹ T₁(x₁) T₁(x₂)`, which is the formula for `N = 1` and `ξ = A`.  This
checks the formula after a linear functional only, not in the skein algebra. -/
theorem linking_chebyshev_one_eightLoopBar (hA : A ^ 12 = 1) :
    spaceLinking A hA (threadLoop A (Chebyshev.C R 1) eightLoopBar) =
      spaceLinking A hA
        ((A : R) • threadLoop A (Chebyshev.C R 1) outerLoop +
          ((A⁻¹ : Rˣ) : R) • (threadLoop A (Chebyshev.C R 1) firstLoop *
            threadLoop A (Chebyshev.C R 1) secondLoop)) := by
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  simp only [threadLoop, Chebyshev.C_one, map_add, map_smul, smul_eq_mul, linking_eightLoopBar,
    linking_outerLoop, linking_firstLoop_mul_secondLoop]
  linear_combination ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * (A : R)) * hab

/-- **The two formulas cannot be exchanged.**  For `A² = -1` in a ring in which `4 ≠ 0`, as for
`A = ±i` in `ℂ`, where `A⁴ = 1` is a primitive first root of unity, the knot `γ` does not satisfy
the formula of the knot `γ̄` for `N = 1`: the linking functional of `ℝ³` takes the value `2A` on
`T₁(γ)` and `-2A` on `A T₁(y) + A⁻¹ T₁(x₁) T₁(x₂)`. -/
theorem chebyshev_one_eightLoop_ne_swapped {A : Rˣ} (hA : (A : R) ^ 2 = -1)
    (h4 : (4 : R) ≠ 0) :
    threadLoop A (Chebyshev.C R 1) eightLoop ≠
      (A : R) • threadLoop A (Chebyshev.C R 1) outerLoop +
        ((A⁻¹ : Rˣ) : R) • (threadLoop A (Chebyshev.C R 1) firstLoop *
          threadLoop A (Chebyshev.C R 1) secondLoop) := by
  intro h
  unfold threadLoop at h
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hB : ((A⁻¹ : Rˣ) : R) = -(A : R) := by
    linear_combination ((A⁻¹ : Rˣ) : R) * hA - (A : R) * hab
  have hA12 : A ^ 12 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination
      ((A : R) ^ 10 - (A : R) ^ 8 + (A : R) ^ 6 - (A : R) ^ 4 + (A : R) ^ 2 - 1) * hA)
  have e := congrArg (spaceLinking A hA12) h
  simp only [Chebyshev.C_one, map_add, map_smul, smul_eq_mul, linking_eightLoop,
    linking_outerLoop, linking_firstLoop_mul_secondLoop] at e
  rw [hB] at e
  have h4A : 4 * (A : R) = 0 := by
    linear_combination e - (6 * (A : R) ^ 3 - 4 * (A : R)) * hA
  exact h4 (by linear_combination ((A⁻¹ : Rˣ) : R) * h4A - 4 * hab)

/-- **The knots `γ` and `γ̄` are different elements of the skein algebra.**  For `A² = -1` in a
ring in which `4 ≠ 0`, as for `A = ±i` in `ℂ`, the classes of `γ` and `γ̄` are different: the
linking functional of `ℝ³` takes the values `2A` and `-2A` on them. -/
theorem thread_eightLoop_ne_thread_eightLoopBar {A : Rˣ} (hA : (A : R) ^ 2 = -1)
    (h4 : (4 : R) ≠ 0) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
        (fun _ => eightLoop) ≠
      threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
        fun _ => eightLoopBar := by
  intro h
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hB : ((A⁻¹ : Rˣ) : R) = -(A : R) := by
    linear_combination ((A⁻¹ : Rˣ) : R) * hA - (A : R) * hab
  have hA12 : A ^ 12 = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    linear_combination
      ((A : R) ^ 10 - (A : R) ^ 8 + (A : R) ^ 6 - (A : R) ^ 4 + (A : R) ^ 2 - 1) * hA)
  have e := congrArg (spaceLinking A hA12) h
  rw [linking_eightLoop, linking_eightLoopBar, hB] at e
  have h4A : 4 * (A : R) = 0 := by
    linear_combination e - 4 * (A : R) * ((A : R) ^ 2 - 1) * hA
  exact h4 (by linear_combination ((A⁻¹ : Rˣ) : R) * h4A - 4 * hab)

/-- The hypothesis of the two formulas is satisfied by `N = 1` and `ξ = i`, whose fourth power
is the primitive first root of unity `1`.  For this `ξ` the classes `T₁(γ)` and `T₁(γ̄)` are
different, and `T₁(γ)` is not the right-hand side `ξ T₁(y) + ξ⁻¹ T₁(x₁) T₁(x₂)` of the formula
of `γ̄`: the two knots cannot be exchanged in the formulas. -/
theorem exists_chebyshev_one_ne_swapped :
    ∃ ξ : ℂˣ, IsPrimitiveRoot ((ξ : ℂ) ^ 4) 1 ∧
      threadLoop ξ (Chebyshev.C ℂ 1) eightLoop ≠ threadLoop ξ (Chebyshev.C ℂ 1) eightLoopBar ∧
      threadLoop ξ (Chebyshev.C ℂ 1) eightLoop ≠
        (ξ : ℂ) ^ (((1 : ℕ) : ℤ) ^ 2) • threadLoop ξ (Chebyshev.C ℂ 1) outerLoop +
          (ξ : ℂ) ^ (-((1 : ℕ) : ℤ) ^ 2) • (threadLoop ξ (Chebyshev.C ℂ 1) firstLoop *
            threadLoop ξ (Chebyshev.C ℂ 1) secondLoop) := by
  have hA : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ 2 = -1 := by
    rw [Units.val_mk0, Complex.I_sq]
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, ?_, ?_, ?_⟩
  · rw [Units.val_mk0, Complex.I_pow_four]
    exact IsPrimitiveRoot.one
  · unfold threadLoop
    rw [Chebyshev.C_one]
    exact thread_eightLoop_ne_thread_eightLoopBar hA h4
  · have e1 : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ (((1 : ℕ) : ℤ) ^ 2) =
        ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) := by simp
    have e2 : ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ (-((1 : ℕ) : ℤ) ^ 2) =
        (((Units.mk0 Complex.I Complex.I_ne_zero)⁻¹ : ℂˣ) : ℂ) := by simp
    rw [e1, e2]
    exact chebyshev_one_eightLoop_ne_swapped hA h4

end Space

end Skein.TwicePuncturedDisc.LoopsSanity
