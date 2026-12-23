/-
The Brieskorn surface.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Brieskorn surface

The equation `z₀^p₀ + z₁^p₁ + z₂^p₂ = 0` describes a complex surface in `ℂ³` that is smooth
outside the origin.  Its points on the unit sphere form the Brieskorn manifold of the exponents, and
the surface without the origin is a cylinder over this manifold.

## Main definition

* `Published3.brieskornSurface p`: the surface of the exponents `p`.
-/

namespace Published3

/-- The **Brieskorn surface** of the exponents `p = (p₀, p₁, p₂)`: the complex surface of the points
`z` of `ℂ³` with `z₀^p₀ + z₁^p₁ + z₂^p₂ = 0`.

See more: hikami-quantum-invariant-brieskorn p.2
Convention: the exponents are any natural numbers; the source has positive ones without common factors. -/
def brieskornSurface (p : Fin 3 → ℕ) : Set (EuclideanSpace ℂ (Fin 3)) :=
  {z | ∑ i, z i ^ p i = 0}

end Published3
