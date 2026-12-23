/-
Covers of boxes replayed along a recorded subdivision.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.Certificate.Check

/-!
# Covers along a recorded subdivision

The test of a cover is evaluated on every box that the halving visits, the boxes that are halved
again included, and on each it tries all its alternatives.  A recorded subdivision avoids this: a
number, given by words of `352` bits, holds in base four and in preorder `0` for a box that is
halved and otherwise the alternative that holds on the box.  Replaying it gives the cover.

## Main definitions

* `VolumeConjecture.Expansion.IntBox.record`: the record.
* `VolumeConjecture.Expansion.IntBox.replay`: the replay.

## Main results

* `VolumeConjecture.Expansion.IntBox.covers_of_replay`: a finished replay gives the cover.
-/

namespace VolumeConjecture.Expansion

namespace IntBox

/-- The record given by words of `352` bits. -/
def record (words : List ℕ) : ℕ := words.foldr (fun w t => w + 2 ^ 352 * t) 0

/-- Checks the alternative of each piece of the subdivision recorded in `t`; returns the rest of
the record. -/
def replay (P : ℕ → IntBox → Bool) : ℕ → IntBox → ℕ → Option ℕ
  | 0, b, t => bif P (t % 4) b then some (t / 4) else none
  | k + 1, b, t => forceNat t fun t =>
    bif Nat.beq (t % 4) 0 then
      (force (b.half false) fun l => replay P k l (t / 4)).bind fun t =>
        force (b.half true) fun u => replay P k u t
    else bif P (t % 4) b then some (t / 4) else none

/-- A finished replay gives the cover by a test that each alternative implies. -/
theorem covers_of_replay {P : ℕ → IntBox → Bool} {Q : IntBox → Bool}
    (hPQ : ∀ m c, P m c = true → Q c = true) :
    ∀ {k : ℕ} {b : IntBox} {t : ℕ}, (replay P k b t).isSome = true → covers Q k b = true
  | 0, b, t, h => by
    rcases hP : P (t % 4) b with _ | _
    · simp [replay, hP] at h
    · exact hPQ _ _ hP
  | k + 1, b, t, h => by
    simp only [replay, forceNat_eq, force_eq] at h
    rcases h0 : Nat.beq (t % 4) 0 with _ | _
    · rcases hP : P (t % 4) b with _ | _
      · simp [h0, hP] at h
      · simp [covers, hPQ _ _ hP]
    · simp only [h0, cond_true, Option.isSome_bind] at h
      rcases hl : replay P k (b.half false) (t / 4) with _ | t'
      · simp [hl] at h
      · simp only [hl, Option.any_some] at h
        exact covers_of_halves (covers_of_replay hPQ (by rw [hl]; rfl)) (covers_of_replay hPQ h)

end IntBox

namespace BoxCertificate

variable {n : ℕ} (C : BoxCertificate n) (D : DilogData n)

/-- The alternatives outside the region: an argument out of range, inside the region, and the
bound of the real value. -/
def outsideCase : ℕ → IntBox → Bool
  | 1, b => D.infeasible b
  | 2, b => C.inRegion D b
  | 3, b => (D.realBound b).any fun B => decide (B < 256 * C.level)
  | _, _ => false

/-- The alternatives on the core: off the region, and the positive form. -/
def concaveCase : ℕ → IntBox → Bool
  | 1, b => C.offRegion D b
  | 2, b => D.formTest b C.saddleIm C.formLower
  | _, _ => false

/-- The alternatives on the lines: off the region, and below the level. -/
def linesCase : ℕ → IntBox → Bool
  | 1, b => C.offRegion D b
  | 2, b => (List.finRange n).all fun i =>
    C.belowLevel D b (C.axisBox i 1) (3373259426 * (C.height : ℤ) / 2 ^ 11) &&
      C.belowLevel D b (C.axisBox i (-1)) (3373259426 * (C.height : ℤ) / 2 ^ 11)
  | _, _ => false

/-- The alternatives on the plane: off the region, in the core, and below the level. -/
def planeCase : ℕ → IntBox → Bool
  | 1, b => C.offRegion D b
  | 2, b => C.inCore b
  | 3, b => C.belowLevel D b C.saddleIm 0
  | _, _ => false

variable {C D}

/-- The outside test from a replay. -/
theorem checkOutside_of_replay (words : List ℕ)
    (h : (IntBox.replay (C.outsideCase D) C.fuel (List.replicate n (0, 256))
      (IntBox.record words)).isSome = true) :
    C.checkOutside D = true := by
  refine IntBox.covers_of_replay (fun m c hm => ?_) h
  unfold outsideCase at hm
  split at hm <;> simp_all

/-- The test of the form from a replay. -/
theorem checkConcave_of_replay (words : List ℕ)
    (h : (IntBox.replay (C.concaveCase D) C.fuel C.core (IntBox.record words)).isSome = true) :
    C.checkConcave D = true := by
  refine IntBox.covers_of_replay (fun m c hm => ?_) h
  unfold concaveCase at hm
  split at hm <;> simp_all

/-- The test on the lines from a replay. -/
theorem checkLines_of_replay (words : List ℕ)
    (h : (IntBox.replay (C.linesCase D) C.fuel C.region (IntBox.record words)).isSome = true) :
    C.checkLines D = true := by
  refine IntBox.covers_of_replay (fun m c hm => ?_) h
  unfold linesCase at hm
  split at hm <;> simp_all

/-- The test on the plane from a replay. -/
theorem checkPlane_of_replay (words : List ℕ)
    (h : (IntBox.replay (C.planeCase D) C.fuel C.region (IntBox.record words)).isSome = true) :
    C.checkPlane D = true := by
  refine IntBox.covers_of_replay (fun m c hm => ?_) h
  unfold planeCase at hm
  split at hm <;> simp_all

end BoxCertificate

end VolumeConjecture.Expansion
