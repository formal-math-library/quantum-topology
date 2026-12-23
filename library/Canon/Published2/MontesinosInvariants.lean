import Mathlib.Data.List.Rotate
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The invariants of Montesinos links

## Main definitions

* `Published2.MontesinosInvariants.HaveSameInvariants`: two Montesinos links have the same sum of
  slopes and the same slopes modulo one, up to dihedral permutation.
-/

namespace Published2.MontesinosInvariants

/-- The Montesinos links `M(e; r₁, …, rₖ)` and `M(e'; r'₁, …, r'ₗ)` **have the same invariants**:
the sums `e + r₁ + ⋯ + rₖ` and `e' + r'₁ + ⋯ + r'ₗ` agree, and the vectors of the classes of the
slopes in `ℚ/ℤ` agree up to dihedral permutation, that is after a rotation and perhaps a reversal.

See more: fkp-guts-surfaces-colored p.117
Convention: a band of `e` half twists is written apart from the rational tangles. -/
structure HaveSameInvariants (e : ℤ) (r : List ℚ) (e' : ℤ) (r' : List ℚ) : Prop where
  /-- The sums of the slopes agree. -/
  sum_eq : e + r.sum = e' + r'.sum
  /-- The slopes modulo one agree up to dihedral permutation. -/
  isRotated : (r.map (↑) : List (AddCircle (1 : ℚ))) ~r r'.map (↑) ∨
    (r.map (↑) : List (AddCircle (1 : ℚ))).reverse ~r r'.map (↑)

end Published2.MontesinosInvariants
