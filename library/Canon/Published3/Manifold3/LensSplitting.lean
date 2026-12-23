/-
The standard Heegaard splitting of genus one of a lens space.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The standard Heegaard splitting of a lens space

The torus `|z| = |w|` cuts the unit sphere of `ℂ²` into the two solid tori `|z| ≤ |w|` and
`|w| ≤ |z|`.  The lens space `L(p, q)` is the quotient of the sphere by a cyclic group of rotations
of the two coordinates, which preserves these solid tori.  Their images in `L(p, q)` are solid tori
again: the two pieces of a Heegaard splitting of genus one.  A meridian of each piece on the common
torus is its attaching circle, and the two circles meet in `p` points.

The lens space is given by its projection `π` from the sphere.

## Main definitions

* `Published3.lensLower π`, `Published3.lensUpper π`: the two solid tori.
* `Published3.lensLowerCircle π`, `Published3.lensUpperCircle π`: their attaching circles.
-/

namespace Published3

open Metric

variable {M : Type*}

/-- The **first solid torus** of the standard splitting of genus one of a lens space, with the
projection `π` of the unit sphere of `ℂ²` onto it: the image of the points `(z, w)` of the sphere
with `|z| ≤ |w|`.

Original citation: Rolfsen, Knots and Links.
See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Proposition
10.1.10 (proof))
Convention: the lens space is given by its projection, as in `Manifold3.IsLensSpaceProjection`; other maps `π` are outside the usual range. -/
def lensLower (π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M) : Set M :=
  π '' {x | ‖x.1 0‖ ≤ ‖x.1 1‖}

/-- The **second solid torus** of the standard splitting of genus one of a lens space, with the
projection `π` of the unit sphere of `ℂ²` onto it: the image of the points `(z, w)` of the sphere
with `|w| ≤ |z|`.

Original citation: Rolfsen, Knots and Links.
See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Proposition
10.1.10 (proof))
Convention: the lens space is given by its projection, as in `Manifold3.IsLensSpaceProjection`; other maps `π` are outside the usual range. -/
def lensUpper (π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M) : Set M :=
  π '' {x | ‖x.1 1‖ ≤ ‖x.1 0‖}

/-- The point `(a, b) / √2` of `ℂ²`, for `a` and `b` of norm one, lies on the unit sphere. -/
private theorem mem_sphere_pair {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (√2)⁻¹ • (!₂[a, b] : EuclideanSpace ℂ (Fin 2)) ∈ sphere 0 1 := by
  simp [norm_smul, EuclideanSpace.norm_eq, ha, hb, one_add_one_eq_two, abs_of_nonneg]

/-- The **attaching circle of the first solid torus** in the standard Heegaard diagram of genus one
of a lens space, with the projection `π` of the unit sphere of `ℂ²` onto it: the meridian
`u ↦ π ((u, 1) / √2)`, which bounds a disc in the first solid torus.

See more: ozsvath-szabo-knot-floer-homology p.11
Convention: the attaching circles are parametrised, each by one coordinate of the sphere. -/
noncomputable def lensLowerCircle (π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M)
    (u : Circle) : M :=
  π ⟨(√2)⁻¹ • !₂[(u : ℂ), 1], mem_sphere_pair u.norm_coe norm_one⟩

/-- The **attaching circle of the second solid torus** in the standard Heegaard diagram of genus one
of a lens space, with the projection `π` of the unit sphere of `ℂ²` onto it: the meridian
`u ↦ π ((1, u) / √2)`, which bounds a disc in the second solid torus.

See more: ozsvath-szabo-knot-floer-homology p.11
Convention: the attaching circles are parametrised, each by one coordinate of the sphere. -/
noncomputable def lensUpperCircle (π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M)
    (u : Circle) : M :=
  π ⟨(√2)⁻¹ • !₂[1, (u : ℂ)], mem_sphere_pair norm_one u.norm_coe⟩

end Published3
