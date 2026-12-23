/-
The conjugate root of a certified root.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.LogRelation

/-!
# The conjugate root

The conjugate of a root of an integer relation is the root in the conjugate ball, and fractions of
integer polynomials at the two roots are conjugate: a certificate at one root serves the mirror
image.

## Main definitions

* `VolumeConjecture.Expansion.RootData.conjRoot`

## Main results

* `VolumeConjecture.Expansion.RootData.IsRoot.conjRoot`
* `VolumeConjecture.Expansion.fracValue_conj`
-/

noncomputable section

open scoped ComplexConjugate

namespace VolumeConjecture.Expansion

/-- The same relation with the conjugate ball. -/
def RootData.conjRoot (R : RootData) : RootData :=
  ⟨R.rel, R.prec, (R.centre.1, -R.centre.2), R.radius⟩

/-- The value at the conjugate point. -/
theorem coeffValue_conj (u : ℂ) (p : List ℤ) :
    coeffValue (conj u) p = conj (coeffValue u p) := by
  induction p with
  | nil => simp
  | cons a l ih => simp [ih, map_intCast]

/-- A fraction at the conjugate point. -/
theorem fracValue_conj (u : ℂ) (x : List ℤ × List ℤ) :
    fracValue (conj u) x = conj (fracValue u x) := by
  rw [fracValue, fracValue, coeffValue_conj, coeffValue_conj, map_div₀]

/-- The conjugate of the root is the root of the conjugate data. -/
theorem RootData.IsRoot.conjRoot {R : RootData} {u : ℂ} (hu : R.IsRoot u) :
    R.conjRoot.IsRoot (conj u) where
  rel_eq := by
    show conj u ^ R.rel.length = coeffValue (conj u) R.rel
    rw [← map_pow, hu.rel_eq, coeffValue_conj]
  mem := hu.mem.star

end VolumeConjecture.Expansion

end
