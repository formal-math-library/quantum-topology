import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcTwist

/-!
# Powers of the twists of the standard surface

The twists about the holes and across the holes compose by adding their numbers of turns, so each
is a power of the twist by one turn.

## Main results

* `Canon.StandardSurface.twist_natCast`: the twist about holes by `n` turns is an `n`-th iterate;
* `Canon.StandardSurface.arcTwist_neg_natCast`: likewise across a hole, in the other sense.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i j k : ℕ}

/-- Turns compose by adding their numbers. -/
theorem turn_add (m n : ℤ) (w : ℝ × ℝ) : turn i j (m + n) w = turn i j m (turn i j n w) := by
  have e : angle i j (m + n) w = angle i j m (turn i j n w) + angle i j n w := by
    simp only [angle, sqDist_turn]
    push_cast
    ring
  ext <;> simp only [turn, add_sub_cancel_left, e, Real.cos_add, Real.sin_add] <;> ring

/-- The twists about the holes compose by adding their numbers of turns. -/
theorem twist_add (h : i < j) (hj : j ≤ g) (m n : ℤ) (p : Surface g) :
    twist g h hj (m + n) p = twist g h hj m (twist g h hj n p) := by
  show twistMap g i j (m + n) p = twistMap g i j m (twistMap g i j n p)
  by_cases hz : 0 < incl p 2
  · have hr := inRegion_turn h hj n hz
    have he : incl (lift g true (turn i j n (plane p))) 2 =
        √(profile g !₂[(turn i j n (plane p)).1, (turn i j n (plane p)).2, 0]) := by
      simp [incl_lift true hr, sign]
    have hpl : plane (lift g true (turn i j n (plane p))) = turn i j n (plane p) := by
      rw [plane, incl_lift true hr]; simp
    simp only [twistMap, hz, if_true, if_pos (he ▸ Real.sqrt_pos.2 (profile_turn_pos h hj n hz)),
      hpl, turn_add]
  · simp [twistMap, hz]

/-- A twist about holes by no turns is the identity. -/
theorem twist_zero (h : i < j) (hj : j ≤ g) (p : Surface g) : twist g h hj 0 p = p := by
  have e := twist_add h hj 0 0 p
  rw [add_zero] at e
  exact ((twist g h hj 0).injective e).symm

/-- The twist about holes by `n` turns is the `n`-th iterate of that by one turn. -/
theorem twist_natCast (h : i < j) (hj : j ≤ g) (n : ℕ) :
    ⇑(twist g h hj n) = (twist g h hj 1)^[n] := by
  funext p
  induction n with
  | zero => exact twist_zero h hj p
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, ← twist_add, Nat.cast_succ, add_comm]

/-- The twist across a hole by `-n` turns is the `n`-th iterate of that by minus one turn. -/
theorem arcTwist_neg_natCast {s : Bool} (hk : k < g) (n : ℕ) :
    ⇑(arcTwist g s hk (-n)) = (arcTwist g s hk (-1))^[n] := by
  funext p
  induction n with
  | zero => exact Band.twist_zero (isAnnularBand_arcBand hk s) p
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.cast_succ, neg_add_rev]
    exact Band.twist_add (isAnnularBand_arcBand hk s) _ _ p

end Canon.StandardSurface

end
