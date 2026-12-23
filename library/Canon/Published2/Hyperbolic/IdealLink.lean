/-
The link of an ideal vertex of a region of hyperbolic 3-space, and of a complex glued from regions.
-/
import Canon.Hyperbolic.Geodesic
import Canon.Hyperbolic.IdealVertex

/-!
# Links of ideal vertices

A polyhedron of hyperbolic space with a vertex at infinity looks, near that vertex, like a cone over
a Euclidean polygon: the polygon of the geodesic rays of the polyhedron that run into the vertex.

## Main definitions

* `Published2.Hyperbolic.idealLink P v`: the link of the region `P` at the point at infinity `v`.
* `Published2.Hyperbolic.gluedLink P φ v`: the link of the vertex `v` of the complex that the face
  pairings `φ` glue from the regions `P i`.
-/

open Hyperbolic

namespace Published2.Hyperbolic

/-- The **link** `L(v)` of the ideal vertex `v` of a polyhedron `P` of hyperbolic 3-space: the set
of the geodesic rays of `P` that run into the point at infinity `v`. A ray is given by the complete
geodesic that it lies on, which has `v` for an end point and near `v` lies in `P`.

See more: thurston-gt3m-notes p.52
See more: thurston-gt3m-notes p.56
Convention: dimension three; two rays on one geodesic are the same element of the link; `P` is any set of points of hyperbolic space, which need not be a polyhedron nor have an ideal vertex at `v`. -/
def idealLink (P : Set UpperHalfSpace) (v : OnePoint ℂ) : Set (Set UpperHalfSpace) :=
  {L | IsGeodesicLine L ∧ (∃ᶠ p in idealNhds v, p ∈ L) ∧ ∀ᶠ p in idealNhds v, p ∈ L → p ∈ P}

variable {ι : Type*} (P : ι → Set UpperHalfSpace)

/-- The rays of the polyhedra `P i` that run into points at infinity: `((i, v), L)` is the ray of
`P i` into `v` on the geodesic `L`. -/
def rays : Set ((ι × OnePoint ℂ) × Set UpperHalfSpace) :=
  {r | r.2 ∈ idealLink (P r.1.1) r.1.2}

variable (φ : ι → ι → Set (UpperHalfSpace ≃ᵢ UpperHalfSpace))

/-- An isometry `g` of `φ i j` glues the ray `r` of `P i` to the ray `s` of `P j`: it carries the
geodesic of `r` to that of `s`, and the point at infinity of `r` to that of `s`. -/
def IsGlued (r s : rays P) : Prop :=
  ∃ g ∈ φ r.1.1.1 s.1.1.1, g '' r.1.2 = s.1.2 ∧
    Filter.map g (idealNhds r.1.1.2) = idealNhds s.1.1.2

/-- The ideal vertices of the glued complex: those of the polyhedra `P i`, two being the same vertex
when a ray into the one is glued to a ray into the other. -/
def IdealVertices : Type _ :=
  Quot fun v w : ι × OnePoint ℂ => ∃ r s, IsGlued P φ r s ∧ r.1.1 = v ∧ s.1.1 = w

/-- The ideal vertex that a ray of the glued complex runs into. -/
def endVertex : Quot (IsGlued P φ) → IdealVertices P φ :=
  Quot.map (fun r => r.1.1) fun r s h => ⟨r, s, h, rfl, rfl⟩

/-- The **link** `L(v)` of an ideal vertex `v` of the complex that is glued from polyhedra `P i` of
hyperbolic 3-space along their faces: the set of all rays of the complex that run into `v`. A ray of
the complex is a ray of one of the polyhedra; one that lies in a face is the same as the ray of the
other polyhedron to which the gluing carries it.

See more: thurston-gt3m-notes p.52
Convention: dimension three; `φ i j` consists of the isometries that glue a face of `P i` to one of `P j`, so that the image of `P i` meets `P j` in this face alone; the definition makes sense for any sets `P i` and any isometries, and then it has a vertex for each point at infinity of each `P i`. -/
def gluedLink (v : IdealVertices P φ) : Set (Quot (IsGlued P φ)) :=
  {r | endVertex P φ r = v}

end Published2.Hyperbolic
