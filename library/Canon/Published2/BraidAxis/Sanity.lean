/-
Tests for closed braids with full twists and for the link formed with the axis.
-/
import Canon.Lemmas.Kirby.HopfTubeWinding
import Canon.Published2.BraidAxis
import Canon.Published2.GreatCircle.Sanity
import Canon.Published2.SphereClosedBraid.Sanity

/-!
# Tests for closed braids together with their axis

Without twists the closed braid is the usual one, and twists add up.  The closure with `k` full
twists is the image of the closed braid under the `k`-fold Rolfsen twist about the axis.  A strand
beside the origin closes up, with one full twist, to the great circle `z₁ = z₂`.  The axis and the
closure of the braid with one strand form the Hopf link, in both directions of the axis, but not
with the other component reversed.
-/

namespace Published2.BraidAxisSanity

open BraidAxis Set SphereClosedBraid
open scoped Manifold Real

/-- Without twists this is the closed braid. -/
theorem twistedClosure_zero (X : Set (ℂ × unitInterval)) : twistedClosure 0 X = closedBraid X := by
  simp [twistedClosure]

/-- The numbers of full twists add up. -/
theorem twistedClosure_add (k l : ℤ) (X : Set (ℂ × unitInterval)) :
    twistedClosure (k + l) X =
      twistedClosure k ((fun p => (Circle.exp (2 * π * l * p.2) * p.1, p.2)) '' X) := by
  rw [twistedClosure, twistedClosure, image_image]
  congr 1
  refine image_congr fun p _ => Prod.ext ?_ rfl
  simp only
  rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  push_cast
  ring_nf

/-- A point lies on the closed braid with `k` full twists when its coordinate on its page, turned
back by `k` times the angle of the page, lies on the braid. -/
theorem mem_twistedClosure_iff {k : ℤ} {X : Set (ℂ × unitInterval)}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ twistedClosure k X ↔ ∃ r > 0, ∃ t : unitInterval, x.1 0 = r * Real.cos (2 * π * t) ∧
      x.1 1 = r * Real.sin (2 * π * t) ∧
        (Circle.exp (-(2 * π * k * t)) * (⟨x.1 2 / r, x.1 3 / r⟩ : ℂ), t) ∈ X := by
  rw [twistedClosure, SphereClosedBraid.Tests.mem_closedBraid_iff]
  refine exists_congr fun r => and_congr_right fun _ => exists_congr fun t =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [mem_image]
  constructor
  · rintro ⟨⟨w, u⟩, h, e⟩
    obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e
    simp only at e1
    rw [← e1, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
      Circle.coe_one, one_mul]
    exact h
  · intro h
    refine ⟨_, h, Prod.ext ?_ rfl⟩
    simp only
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
      Circle.coe_one, one_mul]

/-- The full twists are made by the **Rolfsen twist** about the axis: the `k`-fold Rolfsen twist,
here written with the two complex coordinates exchanged, carries the closed braid to the closure
with `k` full twists. -/
theorem mem_twistedClosure_rolfsenTwist_iff (k : ℤ) (X : Set (ℂ × unitInterval))
    (p : {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 // (⟨x.1 2, x.1 3⟩ : ℂ) ≠ 0})
    {y y' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y.1 = Manifold.swapPairs p.1.1)
    (hy' : y'.1 = Manifold.swapPairs (GreatCircle.rolfsenTwist k p).1.1) :
    y' ∈ twistedClosure k X ↔ y ∈ closedBraid X := by
  obtain ⟨h, h'⟩ := GreatCircle.Sanity.rolfsenTwist_apply k p
  rw [Manifold.swapPairs_apply] at hy hy'
  rw [mem_twistedClosure_iff, SphereClosedBraid.Tests.mem_closedBraid_iff, hy, hy']
  simp only [Matrix.cons_val]
  refine exists_congr fun r => and_congr_right fun hr => exists_congr fun t => ?_
  have e2 := congrArg Complex.re h'
  have e3 := congrArg Complex.im h'
  simp only at e2 e3
  rw [e2, e3]
  refine and_congr_right fun h2 => and_congr_right fun h3 => ?_
  have hw : (⟨p.1.1 2, p.1.1 3⟩ : ℂ) = r * Circle.exp (2 * π * t) := by
    rw [h2, h3, Circle.coe_exp]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hdiv : ∀ a b : ℝ, (⟨a / r, b / r⟩ : ℂ) = ⟨a, b⟩ / r := fun a b => by
    apply Complex.ext <;> simp
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have key : (Circle.exp (-(2 * π * k * t)) : ℂ) *
      ⟨(GreatCircle.rolfsenTwist k p).1.1 0 / r, (GreatCircle.rolfsenTwist k p).1.1 1 / r⟩ =
      ⟨p.1.1 0 / r, p.1.1 1 / r⟩ := by
    rw [hdiv, hdiv, h, hw, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_one, mul_div_cancel_left₀ _ hr', ← Circle.coe_zpow, ← Circle.exp_intCast_mul]
    rw [mul_div_assoc', mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add,
      show -(2 * π * k * (t : ℝ)) + k * (2 * π * t) = 0 by ring, Circle.exp_zero, Circle.coe_one,
      mul_one]
  rw [key]

/-- The vertical strand over the point `1` closes up, with one positive full twist, to the great
circle `z₁ = z₂`. -/
theorem twistedClosure_one_vertical :
    twistedClosure 1 {p | p.1 = 1} = {x | x.1 0 = x.1 2 ∧ x.1 1 = x.1 3} := by
  rw [← SphereClosedBraid.Tests.closedBraid_full_turn, twistedClosure]
  congr 1
  have h : ∀ t : unitInterval, (Circle.exp (2 * π * (1 : ℤ) * t) : ℂ) =
      ⟨Real.cos (2 * π * t), Real.sin (2 * π * t)⟩ := fun t => by
    rw [Circle.coe_exp, Int.cast_one, mul_one]
    apply Complex.ext
    · exact Complex.exp_ofReal_mul_I_re _
    · exact Complex.exp_ofReal_mul_I_im _
  ext ⟨w, t⟩
  constructor
  · rintro ⟨⟨v, u⟩, hv, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    obtain rfl : v = 1 := hv
    simp only [mem_ofPred_eq, mul_one, h]
  · intro hw
    exact ⟨(1, t), rfl, Prod.ext ((mul_one _).trans ((h t).trans (Eq.symm hw))) rfl⟩

/-- The second component of the complex Hopf link is the axis. -/
private theorem range_complexHopf_one :
    range (Kirby.complexHopf 1) = {x | x.1 0 = 0 ∧ x.1 1 = 0} := by
  ext x
  rw [Kirby.mem_range_complexHopf_one_iff]
  change Kirby.swapSphere x ∈ {y | _} ↔ _
  simp [Kirby.coe_swapSphere]

/-- Reversing components does not change their sets of points. -/
private theorem range_reorient {m : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (ε : Fin m → Bool)
    (i : Fin m) : range (L.reorient ε i) = range (L i) :=
  (Function.Involutive.surjective (Knot.Link.flip_flip (ε i))).range_comp (L i)

/-- The braid with one strand, at the origin: its closure and the axis form the **Hopf link**, for
each number of full twists and both directions of the axis. -/
theorem isAxisWithClosure_complexHopf (k : ℤ) (b : Bool) :
    IsAxisWithClosure k {p | p.1 = 0} (Kirby.complexHopf.reorient ![false, b]) := by
  have hX : twistedClosure k {p | p.1 = 0} = range (Kirby.complexHopf 0) := by
    rw [Kirby.range_complexHopf_zero]
    refine Eq.trans ?_ SphereClosedBraid.Tests.closedBraid_one_strand
    rw [twistedClosure]
    congr 1
    ext ⟨w, t⟩
    constructor
    · rintro ⟨⟨v, u⟩, hv, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      obtain rfl : v = 0 := hv
      exact mul_zero _
    · intro hw
      exact ⟨(0, t), rfl, Prod.ext ((mul_zero _).trans (Eq.symm hw)) rfl⟩
  refine ⟨1, (range_reorient _ _ _).trans range_complexHopf_one, ?_, fun i hi => ?_⟩
  · rw [hX, ← range_reorient _ ![false, b]]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi, h⟩
      obtain rfl : i = 0 := by omega
      exact h
    · exact fun h => ⟨0, by simp, h⟩
  · obtain rfl : i = 0 := by omega
    refine ⟨id, strictMono_id, fun s => ⟨1, one_pos, ?_⟩⟩
    have h : Kirby.complexHopf.reorient ![false, b] 0 s = Kirby.complexHopf 0 s := rfl
    rw [h, Kirby.coe_complexHopf_zero]
    simp

/-- The other component has to run along the strands: with this component reversed, the Hopf link is
not made up of the axis and a closed braid in this way, for any braid. -/
theorem not_isAxisWithClosure_complexHopf (k : ℤ) (X : Set (ℂ × unitInterval)) (b : Bool) :
    ¬ IsAxisWithClosure k X (Kirby.complexHopf.reorient ![true, b]) := by
  rintro ⟨a, ha, -, h⟩
  rw [range_reorient] at ha
  obtain rfl : a = 1 := by
    by_contra hne
    obtain rfl : a = 0 := by omega
    have h0 := ha ▸ mem_range_self (f := Kirby.complexHopf 0) 0
    have h1 := h0.1
    rw [Kirby.coe_complexHopf_zero] at h1
    simp at h1
  obtain ⟨θ, hθ, h⟩ := h 0 (by simp)
  have hn : ∀ s, ∃ n : ℤ, θ s - -s = n * (2 * π) := by
    intro s
    obtain ⟨r, hr, h0, h1⟩ := h s
    have e : Kirby.complexHopf.reorient ![true, b] 0 s = Kirby.complexHopf 0 (-s) := rfl
    rw [e, Kirby.coe_complexHopf_zero] at h0 h1
    simp only [Matrix.cons_val] at h0 h1
    have hr1 : r ^ 2 = 1 := by
      have hs := Real.cos_sq_add_sin_sq (-s)
      rw [h0, h1] at hs
      linear_combination hs - r ^ 2 * Real.cos_sq_add_sin_sq (θ s)
    obtain rfl : r = 1 := (pow_eq_one_iff_of_nonneg hr.le two_ne_zero).1 hr1
    exact Knot.cos_sin_eq_iff.1 ⟨by rw [h0, one_mul], by rw [h1, one_mul]⟩
  choose n hn using hn
  have hmono : StrictMono n := by
    intro s t hst
    have h1 := hθ hst
    have h2 : (0 : ℝ) < (n t - n s) * (2 * π) := by linarith [hn s, hn t]
    have h3 := pos_of_mul_pos_left h2 (by positivity)
    exact_mod_cast sub_pos.1 h3
  exact not_countable (α := ℝ) hmono.injective.countable

end Published2.BraidAxisSanity
