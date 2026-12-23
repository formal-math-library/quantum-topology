/-
Matching equations of normal surfaces and vertex solutions.
-/
import Canon.NormalSurface.Cone
import Canon.Published2.NormalSurface.Coordinates

/-!
# Matching equations and vertex solutions

The normal coordinates of the surfaces in a triangulation lie in the Haken normal cone
`NormalSurface.hakenCone`, which is cut out by linear equations, one for each corner of a face
between two tetrahedra. The integral vectors on the extremal rays of this cone are its vertex
solutions.

## Main definitions

* `matchingCoefficient s t F u r P`: the coefficients of a matching equation.
* `IsVertexSolution C v`: the integral vector `v` spans an extremal ray of the cone `C`.
-/

namespace Published2.NormalSurface

variable {V : Type*} [LinearOrder V]

/-- The **coefficient** of the number of discs of the type `P` in the tetrahedron `r`, in the
**matching equation** for the corner `u` of the common face `F` of the tetrahedra `s` and `t`. A
disc with an arc at this corner has the coefficient `1` in `s` and `-1` in `t`, and all other discs
have the coefficient `0`.

See more: hass-lagarias-pippenger-complexity p.15
See more: lackenby-algorithms-3-manifold-theory p.13
Convention: the equation is the arcs in `s` minus the arcs in `t` equal to zero; for `s = t` all coefficients are `0`. -/
def matchingCoefficient (s t F : Finset V) (u : V) (r P : Finset V) : ℤ :=
  ((if r = s then 1 else 0) - if r = t then 1 else 0) * cornerArcs (Pi.single P 1) r F u

/-- The integral vector `v` is a **vertex solution** of the cone `C`: it is not zero and lies on an
extremal ray, a face of dimension one. For the Haken normal cone of a triangulation and an
admissible `v` the normal surface with these coordinates is a vertex surface.

See more: hass-lagarias-pippenger-complexity p.14
Convention: `v` need not be the least integral vector on its ray, for that see `NormalSurface.IsMinimalVertexSolution`, nor fulfil the quadrilateral conditions. -/
def IsVertexSolution {ι : Type*} (C : PointedCone ℝ (ι → ℝ)) (v : ι → ℤ) : Prop :=
  v ≠ 0 ∧ (PointedCone.hull ℝ {fun i => (v i : ℝ)}).IsFaceOf C

end Published2.NormalSurface
