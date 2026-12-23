/-
The closed torus `Circle × Circle` for skein theory: the curves of given slope.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Slope curves on the torus

The closed torus is taken to be `Circle × Circle`, the product of two copies of the unit circle
of `ℂ`.  A pair of integers `(p, q)` gives the closed curve `z ↦ (z ^ p, z ^ q)`, which winds
`p` times along the first factor and `q` times along the second one.  This parametrisation is
injective exactly when `p` and `q` are coprime, and it is then an oriented simple closed curve
on the torus, which does not bound a disc.

## Main definitions

* `Skein.torusSlopeCurve p q h`: the oriented curve of slope `(p, q)`, for coprime `p` and `q`.
* `Skein.torusCurve p q`: the set of all points `(z ^ p, z ^ q)`, for any integers `p` and `q`.
-/

namespace Skein

/-- The set of all points `(z ^ p, z ^ q)` of the torus `Circle × Circle`, for any integers `p`
and `q`: the image of the circle under `z ↦ (z ^ p, z ^ q)`.

For coprime `p` and `q` it is the set of points of the curve of slope `(p, q)`.  For a pair with
greatest common divisor `g ≥ 1` it is the set of points of the curve of the reduced slope
`(p / g, q / g)`, and for the pair `(0, 0)` it is the single point `(1, 1)`. -/
def torusCurve (p q : ℤ) : Set (Circle × Circle) :=
  Set.range fun z : Circle => (z ^ p, z ^ q)

/-- The curve of slope `(p, q)` on the torus `Circle × Circle`, for coprime integers `p` and
`q`: the oriented simple closed curve `z ↦ (z ^ p, z ^ q)`, an injective map of the circle into
the torus.  It winds `p` times along the first circle factor (the longitude `l`) and `q` times
along the second, in the direction in which the argument of `z` increases.  The pair
`(-p, -q)` gives the same curve run backwards.

See more: frohman-gelca-lofaro-a-polynomial p.7
See more: frohman-gelca-torus p.5
Convention: the first integer is the winding number along the first circle factor; the curve is the map z ↦ (z ^ p, z ^ q) itself, which orients it; a pair that is not coprime has no curve. -/
noncomputable def torusSlopeCurve (p q : ℤ) (h : IsCoprime p q) : Circle ↪ Circle × Circle where
  toFun z := (z ^ p, z ^ q)
  inj' z z' hzz := by
    obtain ⟨u, v, huv⟩ := h
    simp only [Prod.mk.injEq] at hzz
    have key : ∀ y : Circle, y = (y ^ p) ^ u * (y ^ q) ^ v := fun y => by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm p u, mul_comm q v, huv, zpow_one]
    rw [key z, key z', hzz.1, hzz.2]

end Skein
