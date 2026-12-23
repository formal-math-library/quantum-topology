/-
The twists of three neighbouring holes computed on their loops.
-/
import Canon.Surface.Wajnryb.Proofs.Words
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Group

/-!
# Twists of a block of three holes on free generators

Seven automorphisms act on seven elements of a group as the twists round, across and over the
gaps of three neighbouring holes act on the loops `m`, `u`, `v` round these holes and `p`, `q`,
`r`, `t` across them and the next, the first hole standing for all the earlier ones. The
identities of the words of Wajnryb's presentation are computed on these elements.

## Main definitions

* `Surface.Wajnryb.IsBlockAction`: the rules.

## Main results

* `Surface.Wajnryb.IsBlockAction.widenMover_apply`, `Surface.Wajnryb.IsBlockAction.otherMover_apply`,
  `Surface.Wajnryb.IsBlockAction.skipMover_apply`, `Surface.Wajnryb.IsBlockAction.shiftMover_apply`:
  the images of the loop round the first two holes;
* `Surface.Wajnryb.IsBlockAction.chain_apply`, `Surface.Wajnryb.IsBlockAction.lantern_apply`: the
  relations on the elements of the block.
-/

namespace Surface.Wajnryb

variable {π : Type*} [Group π]

/-- The rules of the twists on a block `m, u, v` of loops round holes and `p, q, r, t` across. -/
structure IsBlockAction (a : ℕ → MulAut π) (m u v p q r t : π) : Prop where
  /-- The twist round two holes on the first loop. -/
  zero_m : a 0 m = (m * u)⁻¹ * m * (m * u)
  /-- The twist round two holes on the second loop. -/
  zero_u : a 0 u = (m * u)⁻¹ * u * (m * u)
  /-- The twist round two holes on the first loop across. -/
  zero_p : a 0 p = p * (m * u)
  /-- The twist round two holes on the second loop across. -/
  zero_q : a 0 q = q * (m * u)
  /-- The twist round two holes fixes the other elements. -/
  zero_v : a 0 v = v
  /-- The twist round two holes fixes the other elements. -/
  zero_r : a 0 r = r
  /-- The twist round two holes fixes the other elements. -/
  zero_t : a 0 t = t
  /-- The twist round the first hole. -/
  one_p : a 1 p = p * m
  /-- The twist round the first hole fixes the other elements. -/
  one_fix : ∀ z ∈ [m, u, v, q, r, t], a 1 z = z
  /-- The twist over the first gap on the loop before it. -/
  two_m : a 2 m = m * (p⁻¹ * q)
  /-- The twist over the first gap on the loop after it. -/
  two_u : a 2 u = (p⁻¹ * q)⁻¹ * u
  /-- The twist over the first gap fixes the other elements. -/
  two_fix : ∀ z ∈ [v, p, q, r, t], a 2 z = z
  /-- The twist round the second hole. -/
  three_q : a 3 q = q * u
  /-- The twist round the second hole fixes the other elements. -/
  three_fix : ∀ z ∈ [m, u, v, p, r, t], a 3 z = z
  /-- The twist over the second gap on the loop before it. -/
  four_u : a 4 u = u * (q⁻¹ * r)
  /-- The twist over the second gap on the loop after it. -/
  four_v : a 4 v = (q⁻¹ * r)⁻¹ * v
  /-- The twist over the second gap fixes the other elements. -/
  four_fix : ∀ z ∈ [m, p, q, r, t], a 4 z = z
  /-- The twist round the third hole. -/
  five_r : a 5 r = r * v
  /-- The twist round the third hole fixes the other elements. -/
  five_fix : ∀ z ∈ [m, u, v, p, q, t], a 5 z = z
  /-- The twist over the third gap on the loop before it. -/
  six_v : a 6 v = v * (r⁻¹ * t)
  /-- The twist over the third gap fixes the other elements. -/
  six_fix : ∀ z ∈ [m, u, p, q, r, t], a 6 z = z

namespace IsBlockAction

variable {a : ℕ → MulAut π} {m u v p q r t : π}

/-- The inverse of an automorphism from a value. -/
theorem inv_apply_eq {f : MulAut π} {z w : π} (h : f z = w) : f⁻¹ w = z := by
  rw [← h, MulAut.inv_apply_self]

variable (h : IsBlockAction a m u v p q r t)
include h

/-- The inverse rules of the twist round two holes. -/
theorem inv_zero :
    (a 0)⁻¹ m = m * u * m * (m * u)⁻¹ ∧ (a 0)⁻¹ u = m * u * u * (m * u)⁻¹ ∧
      (a 0)⁻¹ p = p * (m * u)⁻¹ ∧ (a 0)⁻¹ q = q * (m * u)⁻¹ ∧
      (a 0)⁻¹ v = v ∧ (a 0)⁻¹ r = r ∧ (a 0)⁻¹ t = t := by
  refine ⟨inv_apply_eq ?_, inv_apply_eq ?_, inv_apply_eq ?_, inv_apply_eq ?_,
    inv_apply_eq h.zero_v, inv_apply_eq h.zero_r, inv_apply_eq h.zero_t⟩ <;>
    simp [h.zero_m, h.zero_u, h.zero_p, h.zero_q, mul_assoc]

/-- The inverse rules of the twists over the gaps and round the holes. -/
theorem inv_moves :
    (a 1)⁻¹ p = p * m⁻¹ ∧ (a 2)⁻¹ m = m * (p⁻¹ * q)⁻¹ ∧ (a 2)⁻¹ u = p⁻¹ * q * u ∧
      (a 3)⁻¹ q = q * u⁻¹ ∧ (a 4)⁻¹ u = u * (q⁻¹ * r)⁻¹ ∧ (a 4)⁻¹ v = q⁻¹ * r * v ∧
      (a 5)⁻¹ r = r * v⁻¹ ∧ (a 6)⁻¹ v = v * (r⁻¹ * t)⁻¹ := by
  refine ⟨inv_apply_eq ?_, inv_apply_eq ?_, inv_apply_eq ?_, inv_apply_eq ?_, inv_apply_eq ?_,
    inv_apply_eq ?_, inv_apply_eq ?_, inv_apply_eq ?_⟩
  · simp [h.one_p, h.one_fix m (by simp)]
  · simp [h.two_m, h.two_fix p (by simp), h.two_fix q (by simp), mul_assoc]
  · simp [h.two_u, h.two_fix p (by simp), h.two_fix q (by simp), mul_assoc]
  · simp [h.three_q, h.three_fix u (by simp)]
  · simp [h.four_u, h.four_fix q (by simp), h.four_fix r (by simp), mul_assoc]
  · simp [h.four_v, h.four_fix q (by simp), h.four_fix r (by simp), mul_assoc]
  · simp [h.five_r, h.five_fix v (by simp)]
  · simp [h.six_v, h.six_fix r (by simp), h.six_fix t (by simp), mul_assoc]

/-- The inverses fix what the twists fix. -/
theorem inv_fix {i : ℕ} {z : π} (hz : a i z = z) : (a i)⁻¹ z = z := inv_apply_eq hz

/-- The image of the loop round two holes on the other boundary circle. -/
theorem otherMover_apply :
    otherMover a (m * u) = r⁻¹ * (p * m * p⁻¹ * (q * u * q⁻¹))⁻¹ * r := by
  simp [otherMover, h.one_p, h.one_fix, h.two_m, h.two_u, h.two_fix, h.three_q, h.three_fix,
    h.four_u, h.four_v, h.four_fix, mul_assoc]

/-- The image of the loop round two holes that skips the middle one. -/
theorem skipMover_apply : skipMover a (m * u) = m * v := by
  simp [skipMover, h.three_q, h.three_fix, h.four_u, h.four_v, h.four_fix, h.five_r, h.five_fix,
    mul_assoc]

/-- The image of the loop round two holes shifted by one. -/
theorem shiftMover_apply : shiftMover a (m * u) = u * v := by
  simp [shiftMover, skipMover, h.one_p, h.one_fix, h.two_m, h.two_u, h.two_fix, h.three_q,
    h.three_fix, h.four_u, h.four_v, h.four_fix, h.five_r, h.five_fix, mul_assoc]

/-- The image of the loop round two holes widened to three. -/
theorem widenMover_apply :
    widenMover a (m * u) = m * u * v * t⁻¹ * q * p⁻¹ * t * (m * u * v) *
      (m * u * v * t⁻¹ * q * p⁻¹ * t)⁻¹ := by
  obtain ⟨i0m, i0u, i0p, i0q, i0v, i0r, i0t⟩ := h.inv_zero
  obtain ⟨-, i2m, i2u, i3q, i4u, i4v, i5r, i6v⟩ := h.inv_moves
  have f2 : ∀ z ∈ [v, p, q, r, t], (a 2)⁻¹ z = z := fun z hz => h.inv_fix (h.two_fix z hz)
  have f3 : ∀ z ∈ [m, u, v, p, r, t], (a 3)⁻¹ z = z := fun z hz => h.inv_fix (h.three_fix z hz)
  have f4 : ∀ z ∈ [m, p, q, r, t], (a 4)⁻¹ z = z := fun z hz => h.inv_fix (h.four_fix z hz)
  have f5 : ∀ z ∈ [m, u, v, p, q, t], (a 5)⁻¹ z = z := fun z hz => h.inv_fix (h.five_fix z hz)
  have f6 : ∀ z ∈ [m, u, p, q, r, t], (a 6)⁻¹ z = z := fun z hz => h.inv_fix (h.six_fix z hz)
  simp only [MulAut.inv_def] at i0m i0u i0p i0q i0v i0r i0t i2m i2u i3q i4u i4v i5r i6v
  simp only [MulAut.inv_def] at f2 f3 f4 f5 f6
  simp [widenMover, MulAut.inv_def, h.one_p, h.one_fix, h.two_m, h.two_u, h.two_fix, h.three_q, h.three_fix,
    h.four_u, h.four_v, h.four_fix, i0m, i0u, i0p, i0q, i0v, i0r, i0t, i2m, i2u, i3q, i4u, i4v,
    i5r, i6v, f2, f3, f4, f5, f6, mul_assoc]

/-- The chain relation on the elements of the block. -/
theorem chain_apply : ∀ z ∈ [m, u, v, p, q, r],
    ((a 1 * a 2 * a 3) ^ 4) z = (a 0 * otherWord a) z := by
  obtain ⟨i1p, i2m, i2u, i3q, i4u, i4v, -, -⟩ := h.inv_moves
  have f1 : ∀ z ∈ [m, u, v, q, r, t], (a 1)⁻¹ z = z := fun z hz => h.inv_fix (h.one_fix z hz)
  have f2 : ∀ z ∈ [v, p, q, r, t], (a 2)⁻¹ z = z := fun z hz => h.inv_fix (h.two_fix z hz)
  have f3 : ∀ z ∈ [m, u, v, p, r, t], (a 3)⁻¹ z = z := fun z hz => h.inv_fix (h.three_fix z hz)
  have f4 : ∀ z ∈ [m, p, q, r, t], (a 4)⁻¹ z = z := fun z hz => h.inv_fix (h.four_fix z hz)
  simp only [MulAut.inv_def] at i1p i2m i2u i3q i4u i4v f1 f2 f3 f4
  simp [otherWord, otherMover, pow_succ, MulAut.inv_def, h.zero_m, h.zero_u, h.zero_p, h.zero_q,
    h.zero_v, h.zero_r, h.one_p, h.one_fix, h.two_m, h.two_u, h.two_fix, h.three_q, h.three_fix,
    h.four_u, h.four_v, h.four_fix, i1p, i2m, i2u, i3q, i4u, i4v, f1, f2, f3, f4, mul_assoc]

/-- The lantern relation on the elements of the block, the twist round the three holes given by
its rules. -/
theorem lantern_apply {R : MulAut π} (hm : ∀ z ∈ [m, u, v], R z = (m * u * v)⁻¹ * z * (m * u * v))
    (hp : ∀ z ∈ [p, q, r], R z = z * (m * u * v)) :
    ∀ z ∈ [m, u, v, p, q, r],
      (a 0 * lanternWord a 1 * lanternWord a 0) z = (a 1 * a 3 * a 5 * R) z := by
  obtain ⟨i1p, i2m, i2u, i3q, i4u, i4v, i5r, -⟩ := h.inv_moves
  have f1 : ∀ z ∈ [m, u, v, q, r, t], (a 1)⁻¹ z = z := fun z hz => h.inv_fix (h.one_fix z hz)
  have f2 : ∀ z ∈ [v, p, q, r, t], (a 2)⁻¹ z = z := fun z hz => h.inv_fix (h.two_fix z hz)
  have f3 : ∀ z ∈ [m, u, v, p, r, t], (a 3)⁻¹ z = z := fun z hz => h.inv_fix (h.three_fix z hz)
  have f4 : ∀ z ∈ [m, p, q, r, t], (a 4)⁻¹ z = z := fun z hz => h.inv_fix (h.four_fix z hz)
  have f5 : ∀ z ∈ [m, u, v, p, q, t], (a 5)⁻¹ z = z := fun z hz => h.inv_fix (h.five_fix z hz)
  simp only [MulAut.inv_def] at i1p i2m i2u i3q i4u i4v i5r f1 f2 f3 f4 f5
  simp [lanternWord, skipMover, shiftMover, MulAut.inv_def, hm, hp, h.zero_m, h.zero_u, h.zero_p,
    h.zero_q, h.zero_v, h.zero_r, h.one_p, h.one_fix, h.two_m, h.two_u, h.two_fix, h.three_q,
    h.three_fix, h.four_u, h.four_v, h.four_fix, h.five_r, h.five_fix, i1p, i2m, i2u, i3q, i4u,
    i4v, i5r, f1, f2, f3, f4, f5, mul_assoc]

end IsBlockAction

end Surface.Wajnryb
