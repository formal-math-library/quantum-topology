/-
The PI-degree of a ring.
-/
import Canon.RingTheory.RankOverCenter
import Mathlib.SetTheory.Cardinal.ToNat

/-!
# PI-degree

The PI-degree of a prime ring that is a finitely generated module over its centre is the natural
number whose square is the rank of the ring over its centre.
-/

/-- The PI-degree of a prime ring `R` that is a finitely generated module over its centre: the
natural number `D` such that `D ^ 2` is the rank of `R` over its centre.  It is the integer
square root of that rank, taken for every ring; on a ring that is not prime, or not a finitely
generated module over its centre, this is a default value.

See more: korinman-unicity-reduced-stated p.2
Convention: the source's notion on its domain, the prime rings that are finite modules over their centre, where the rank is a square; on every other ring the value is a default, the integer part of the square root of the rank over the centre if finite and zero if not, not claimed to be a PI-degree -/
noncomputable def Ring.piDegreeB (R : Type*) [Ring R] : ℕ :=
  Nat.sqrt (Cardinal.toNat (Ring.rankOverCenterB R))
