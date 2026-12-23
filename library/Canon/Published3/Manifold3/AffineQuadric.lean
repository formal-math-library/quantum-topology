/-
Neighbourhoods of the sphere in the complex affine quadric.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Tubes in the affine quadric

The points of the complex quadric `∑ zᵢ² = 1` with small imaginary part form a neighbourhood of the
real sphere in it, a bundle of discs isomorphic to one in the cotangent bundle of the sphere.

## Main definitions

* `Published3.quadricTube ι r`: the part of the quadric with `‖Im z‖ < r`.
-/

namespace Published3

/-- The **tube of radius `r` about the sphere in the affine quadric**: the points `z` of complex
space with `∑ zᵢ² = 1` whose imaginary part has Euclidean norm less than `r`. With three
coordinates it is a neighbourhood of the 2-sphere in the Milnor fibre of type `A₁`.

Original citation: Milnor, Singular Points of Complex Hypersurfaces.
See more: standard notion (Seade, On Milnor's fibration theorem and its offspring after 50 years,
arXiv:1810.08673)
Convention: coordinates indexed by any finite type; for `r ≤ 0` the tube is empty. -/
def quadricTube (ι : Type*) [Fintype ι] (r : ℝ) : Set (ι → ℂ) :=
  {z | ∑ i, z i ^ 2 = 1 ∧ √(∑ i, (z i).im ^ 2) < r}

end Published3
