/-
The finite sum for the coloured Jones polynomial of a double twist knot.
-/
import Canon.Lemmas.MelvinMorton.StateSum
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Matrix.Basic

/-!
# The sum over the ends of two bands

In the representation of dimension `N + 1` a strand has `N + 1` states.  A crossing of two parallel
strands is a matrix over the pairs of states, and a band of crossings is a power of it.  The
coloured Jones polynomial of a double twist knot is, up to sign and a power of the variable, a sum
of products of entries of two such powers, `twoBandSum`.

## Main definitions

* `KashaevVolumeConjecture.DoubleTwist.crossingMatrix`: the matrix of a crossing.
* `KashaevVolumeConjecture.DoubleTwist.twoBandSum`: the sum for two bands.
-/

open Finset MelvinMorton

namespace KashaevVolumeConjecture.DoubleTwist

variable {R : Type*} [CommRing R]

/-- The states of two parallel strands. -/
abbrev Pair (N : ℕ) : Type := Fin (N + 1) × Fin (N + 1)

/-- The entry of the matrix of a crossing from `(x, y)` to `(x', y')`, where
`x + y = x' + y'`. -/
def crossingEntry (N : ℕ) (q : Rˣ) (x y x' : ℕ) : R :=
  (-1) ^ (x + y) * ↑(q ^ (((x + y).choose 2 : ℤ) + y * (N - x' + 1) - N * (x + y))) *
    gaussBinom (q : R) x' y * ∏ i ∈ range (x' - y), (1 - (q : R) ^ (N - x' + i + 1))

/-- The matrix of a crossing of two parallel strands, of either hand. -/
def crossingMatrix (N : ℕ) (q : Rˣ) (t : Bool) : Matrix (Pair N) (Pair N) R := fun X Y =>
  if (X.1 + X.2 : ℕ) = Y.1 + Y.2 then
    if t then crossingEntry N q X.1 X.2 Y.1 else crossingEntry N q⁻¹ X.2 X.1 Y.2
  else 0

/-- The sum for a horizontal band of `n` crossings and a vertical band of `m` crossings. -/
def twoBandSum (N : ℕ) (q : Rˣ) (s t : Bool) (n m : ℕ) : R :=
  ∑ x : Fin (N + 1), ∑ X : Pair N, (q : R) ^ (X.2 * (N - x + 1) : ℕ) *
    (crossingMatrix N q s ^ n) (x, 0) X * (crossingMatrix N q t ^ m) (x.rev, X.1) (0, X.2.rev)

variable {S : Type*} [CommRing S] (f : R →+* S) (N : ℕ) (q : Rˣ)

/-- The entries of the matrices commute with ring homomorphisms. -/
theorem map_crossingEntry (x y x' : ℕ) :
    f (crossingEntry N q x y x') = crossingEntry N (Units.map (f : R →* S) q) x y x' := by
  simp only [crossingEntry, map_mul, map_pow, map_neg, map_one, map_prod, map_sub, map_gaussBinom,
    ← map_zpow]
  rfl

/-- The matrices commute with ring homomorphisms. -/
theorem map_crossingMatrix (t : Bool) :
    f.mapMatrix (crossingMatrix N q t) = crossingMatrix N (Units.map (f : R →* S) q) t := by
  ext X Y
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, crossingMatrix, crossingMatrix, ← map_inv,
    ← map_crossingEntry, ← map_crossingEntry, apply_ite f, apply_ite f, map_zero]

/-- The sum for two bands commutes with ring homomorphisms. -/
theorem map_twoBandSum (s t : Bool) (n m : ℕ) :
    f (twoBandSum N q s t n m) = twoBandSum N (Units.map (f : R →* S) q) s t n m := by
  have h (M : Matrix (Pair N) (Pair N) R) (k : ℕ) (X Y : Pair N) :
      (f.mapMatrix M ^ k) X Y = f ((M ^ k) X Y) := by
    rw [← map_pow]
    rfl
  simp only [twoBandSum, map_sum, map_mul, map_pow, ← map_crossingMatrix, h]
  rfl

end KashaevVolumeConjecture.DoubleTwist
