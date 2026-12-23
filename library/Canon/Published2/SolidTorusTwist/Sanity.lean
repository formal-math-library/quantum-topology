/-
Tests for the twists of the solid torus.
-/
import Canon.Knot.Peripheral.Sanity
import Canon.Published2.SolidTorusTwist

/-!
# Tests for the twists of the solid torus

The values on the discs over the points of the circle, on the core and on the longitude; the
twists form a group isomorphic to the integers; the twist of the solid torus is the restriction of
that of the open solid torus, and on the boundary torus it is the linear map with rows `(1, 0)` and
`(k, 1)`; the twist keeps the meridian of a tube of a knot and adds `k` meridians to its parallel.
-/

namespace Published2.SolidTorusTwistSanity

open SolidTorusTwist
open scoped Manifold ContDiff

/-- Value. Over the point of angle `θ` the plane is turned by the angle `k θ`: from the cut at
`θ = 0` to its other side at `θ = 2π` the planes make `k` full turns. -/
theorem openTwist_exp (k : ℤ) (θ : ℝ) (z : ℂ) :
    openTwist k (Circle.exp θ, z) = (Circle.exp θ, Complex.exp ((k * θ : ℝ) * Complex.I) * z) := by
  refine Prod.ext rfl ?_
  change ((Circle.exp θ ^ k : Circle) : ℂ) * z = _
  rw [← Circle.exp_intCast_mul, Circle.coe_exp]

/-- Value. The twist fixes the core of the solid torus. -/
theorem openTwist_core (k : ℤ) (w : Circle) : openTwist k (w, 0) = (w, 0) :=
  Prod.ext rfl (mul_zero _)

/-- Value. The longitude goes to the curve that runs once along the core and `k` times around
it. -/
theorem openTwist_longitude (k : ℤ) (w : Circle) :
    openTwist k (w, 1) = (w, ((w ^ k : Circle) : ℂ)) :=
  Prod.ext rfl (mul_one _)

/-- Property. The twist by `0` turns is the identity. -/
theorem openTwist_zero : openTwist 0 = Diffeomorph.refl _ _ _ := by
  refine Diffeomorph.ext fun p => Prod.ext rfl ?_
  change ((p.1 ^ (0 : ℤ) : Circle) : ℂ) * p.2 = p.2
  rw [zpow_zero, Circle.coe_one, one_mul]

/-- Property. The twist by `l` turns followed by that by `k` turns is the twist by `k + l`
turns. -/
theorem openTwist_add (k l : ℤ) : (openTwist l).trans (openTwist k) = openTwist (k + l) := by
  refine Diffeomorph.ext fun p => Prod.ext rfl ?_
  change ((p.1 ^ k : Circle) : ℂ) * (((p.1 ^ l : Circle) : ℂ) * p.2) =
    ((p.1 ^ (k + l) : Circle) : ℂ) * p.2
  rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add]

/-- Non-example. Twists by different numbers of turns are different maps; in particular only the
twist by `0` turns is the identity. -/
theorem openTwist_injective : Function.Injective openTwist := by
  intro k l h
  have h1 : Circle.exp 1 ^ k = Circle.exp 1 ^ l := by
    have h2 := (openTwist_longitude k (Circle.exp 1)).symm.trans
      ((congrArg (fun f => f (Circle.exp 1, (1 : ℂ))) h).trans (openTwist_longitude l (Circle.exp 1)))
    exact Circle.ext (congrArg Prod.snd h2)
  rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, mul_one, mul_one,
    Circle.exp_eq_exp] at h1
  obtain ⟨m, hm⟩ := h1
  have h3 : ((k - l : ℤ) : ℝ) = (2 * m : ℤ) * Real.pi := by
    push_cast
    linarith
  by_contra hkl
  have h4 : (2 * m : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_mul, Int.cast_eq_zero, sub_eq_zero] at h3
    exact hkl h3
  exact (irrational_pi.intCast_mul h4).ne_int (k - l) h3.symm

/-- Link. The twist of the solid torus is the restriction of that of the open solid torus. -/
theorem openTwist_coe (k : ℤ) (p : Circle × Metric.closedBall (0 : ℂ) 1) :
    openTwist k (p.1, (p.2 : ℂ)) = ((twist k p).1, ((twist k p).2 : ℂ)) :=
  rfl

/-- Link. The twist of the solid torus is the map used by the lemmas on tubes of knots. -/
theorem coe_twist (k : ℤ) : ⇑(twist k) = Knot.solidTorusTwist k :=
  rfl

/-- Link. On the boundary torus the twist is the linear map of the torus with the rows `(1, 0)`
and `(k, 1)`. -/
theorem twist_torusInclusion (k : ℤ) (p : Circle × Circle) :
    twist k (Knot.torusInclusion p) = Knot.torusInclusion (Torus.linMap 1 0 k 1 p) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change p.1 = p.1 ^ (1 : ℤ) * p.2 ^ (0 : ℤ)
    rw [zpow_one, zpow_zero, mul_one]
  · change ((p.1 ^ k : Circle) : ℂ) * (p.2 : ℂ) = ((p.1 ^ k * p.2 ^ (1 : ℤ) : Circle) : ℂ)
    rw [zpow_one, Circle.coe_mul]

/-- Property. The twist by `k` turns changes the framing of a knot by `k`: a tube of `K` composed
with the twist is a tube of `K` with the same meridians, whose parallel is the old one times the
`k`-th power of the meridian. -/
theorem parallel_comp_twist {M : Type*} [TopologicalSpace M] {K : Set M}
    {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M} (h : Knot.IsTube K ν) (k : ℤ) :
    ∃ h' : Knot.IsTube K (ν ∘ twist k), ∀ p : Circle × Circle,
      h'.meridian p = h.meridian (p.1, p.1 ^ k * p.2) ∧
        h'.parallel p =
          h.parallel (p.1, p.1 ^ k * p.2) * h.meridian (p.1, p.1 ^ k * p.2) ^ k :=
  ⟨h.twist k, fun p => ⟨h.meridian_twist k p, h.parallel_twist k p⟩⟩

end Published2.SolidTorusTwistSanity
