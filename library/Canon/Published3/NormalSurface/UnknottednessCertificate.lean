/-
The certificate of Hass, Lagarias and Pippenger that a knot is trivial.
-/
import Canon.NormalSurface.Cone

/-!
# Unknottedness certificates

A knot is trivial exactly when its exterior contains a properly embedded disc whose boundary is a
longitude of the knot.  In a triangulated exterior with a marked meridian such a disc can be given
by its normal coordinates, and these can be checked by linear algebra and counting: the disc crosses
the meridian an odd number of times, and its Euler characteristic is one.

## Main definition

* `Published3.NormalSurface.IsUnknottednessCertificate K γ v`: the vector `v` is such a certificate.
-/

noncomputable section

open Finset NormalSurface

open scoped Classical

namespace Published3.NormalSurface

variable {n : ℕ}

/-- The number of cells of a normal surface in the face `A` of the complex `K`: its points on an
edge `A`, its normal arcs in a triangle `A` or its discs in a tetrahedron `A`.  The surface is given
by the numbers `x` of its discs of each type in each tetrahedron.  A disc in a tetrahedron with the
face `A` has a cell in `A` when it separates the vertices of `A`.  In a triangulated 3-manifold all
tetrahedra with this face show the same cells, so the sum over these tetrahedra is divided by their
number. -/
def cellCount (K : AbstractSimplicialComplex (Fin n))
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ) (A : Finset (Fin n)) : ℤ :=
  (∑ i with A ⊆ i.1.1 ∧ (A ∩ discCut i.1.1 i.2).Nonempty ∧ (A \ discCut i.1.1 i.2).Nonempty, x i) /
    #{s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} | A ⊆ s.1}

/-- The Euler characteristic of the normal surface with the numbers `x` of discs: the points on the
edges, less the arcs in the triangles, plus the discs in the tetrahedra. -/
def eulerChar (K : AbstractSimplicialComplex (Fin n))
    (x : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ) : ℤ :=
  ∑ A with A ∈ K, (-1) ^ A.card * cellCount K x A

/-- The vector `v` is an **unknottedness certificate** for a knot with the triangulated exterior
`K`, in whose boundary the edges in `γ` form a meridian of the knot.  It is a minimal vertex
solution of the matching equations, hence belongs to a connected surface; in each tetrahedron it has
squares of at most one type; the Euler characteristic is `1`; and the surface has an odd number of
points on the meridian.  So the surface is a disc, and its boundary is not trivial in the boundary
of the exterior.

See more: hass-lagarias-pippenger-complexity p.21
See more: hass-lagarias-pippenger-complexity p.25
Convention: a vertex solution, as on p. 25, where the surface is connected by itself; on p. 21 the solution is fundamental and connectedness is a condition of its own. -/
def IsUnknottednessCertificate (K : AbstractSimplicialComplex (Fin n))
    (γ : Finset (Finset (Fin n))) (v : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7 → ℤ) :
    Prop :=
  IsMinimalVertexSolution (hakenCone K) v ∧
    (∀ s k l, 4 ≤ k → 4 ≤ l → v (s, k) ≠ 0 → v (s, l) ≠ 0 → k = l) ∧
    eulerChar K v = 1 ∧ Odd (∑ e ∈ γ, cellCount K v e)

end Published3.NormalSurface

end
