/-
The Euler characteristic of the base orbifold of a Seifert fibration.
-/
import Canon.Manifold3.SeifertInvariants
import Canon.Published3.Seifert.OrbifoldEulerCharacteristic

/-!
# The Euler characteristic of the base

The base of a Seifert fibration of a closed 3-manifold is an orbifold with a cone point for each
exceptional fibre.  Its Euler characteristic is a rational number, which together with the Euler
number determines the geometry of the manifold.

## Main definitions

* `Published3.Seifert.baseCharacteristic I`: the Euler characteristic of the base.
* `Published3.Seifert.HasAsphericalBase I`: normalised invariants over an aspherical base.
-/

namespace Published3.Seifert

/-- The **Euler characteristic of the base orbifold** of a Seifert fibration with the invariants
`(b, Σ; (α₁, β₁), …, (α_r, β_r))`, the surface `Σ` with a cone point of the order `α_i` for each
exceptional fibre.

See more: wilkes-profinite-rigidity-seifert p.24 -/
noncomputable def baseCharacteristic (I : Manifold3.SeifertSymbol) : ℚ :=
  orbifoldEulerChar I.orientableBase I.genus 0 fun i => (I.pairs.toList.get i).1

/-- The tuple `I` consists of normalised Seifert invariants over an **aspherical base**, that is
over a Euclidean or hyperbolic orbifold: its Euler characteristic is not positive.  These are the
fibrations whose base has an infinite orbifold fundamental group.

See more: wilkes-profinite-rigidity-seifert p.24 -/
def HasAsphericalBase (I : Manifold3.SeifertSymbol) : Prop :=
  I.IsNormalised ∧ (I.orientableBase = false → I.genus ≠ 0) ∧ baseCharacteristic I ≤ 0

end Published3.Seifert
