import Canon.Quantum.GroundSpace
import Canon.Quantum.HamiltonianSchema
import Canon.Triangulation.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Stable Hamiltonian schemas

A Hamiltonian schema is stable when the Hamiltonians of all triangulations of closed surfaces
satisfy the two axioms of topological quantum order of Bravyi, Hastings and Michalakis, on the
regions up to a size that grows like a power of the number of vertices. The first axiom, error
correction, asks that no operator on a small region tells two ground states apart. The second,
homogeneity of the ground states, asks that the ground states of the terms near a small region
look, on the region, like the ground states of the whole Hamiltonian. The regions lie in an
open disk and enclose no hole: on a ring around a hole the second axiom fails for the toric
code, whose loop operator around the hole is fixed by the plaquettes inside the hole and by no
term near the ring.

## Main definitions

* `Quantum.IsTQO1`: a subspace on which every operator on a region acts as a scalar, after
  compression.
* `Quantum.IsTQO2`: two subspaces that the operators on a region annihilate together.
* `Quantum.vertexBall`: the part of a triangulated space within a number of edges of a vertex.
* `Quantum.LiesInOpenDisk`: the sets that lie in an open disk of a space.
* `Quantum.IsConnectedBeyond`: the vertices of the component of a vertex beyond a distance from
  it are joined to one another, so that the part within that distance encloses no hole.
* `Quantum.starNeighbourhood`: a region of sites with its nearest neighbours.
* `Quantum.HamiltonianSchema.regionHamiltonian`: the sum of the terms of a schema inside a
  region.
* `Quantum.HamiltonianSchema.IsTQO`: the two axioms for the Hamiltonian of one triangulation,
  up to a scale.
* `Quantum.HamiltonianSchema.IsStable`: the stable Hamiltonian schemas.
-/

namespace Quantum

section Subspaces

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The subspace `G` of a system with sites `X` satisfies the error correction axiom on the set
`A` of sites: every operator `O = M ⊗ Id` that acts only on the sites of `A` is a multiple of
the identity on `G` after compression, `⟪ψ, O φ⟫ = z ⟪ψ, φ⟫` for one complex number `z` and all
`ψ`, `φ` in `G`. In terms of the orthogonal projection `P` onto `G` this reads `P O P = z P`. -/
def IsTQO1 (G : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) (A : Finset X) : Prop :=
  ∀ M : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ, ∃ z : ℂ, ∀ ψ ∈ G, ∀ φ ∈ G,
    inner ℂ ψ (localOpOn A M φ) = z * inner ℂ ψ φ

/-- The subspaces `G` and `G'` of a system with sites `X` are homogeneous on the set `A` of
sites: an operator `O = M ⊗ Id` that acts only on the sites of `A` annihilates `G` exactly when
it annihilates `G'`. In terms of the orthogonal projections `P` and `P'` onto the two subspaces
this reads `O P = 0 ↔ O P' = 0`: the partial traces of `P` and `P'` over the sites outside `A`
have the same kernel. -/
def IsTQO2 (G G' : Submodule ℂ (EuclideanSpace ℂ (∀ x, L x))) (A : Finset X) : Prop :=
  ∀ M : Matrix (∀ i : A, L i) (∀ i : A, L i) ℂ,
    (∀ ψ ∈ G, localOpOn A M ψ = 0) ↔ ∀ ψ ∈ G', localOpOn A M ψ = 0

end Subspaces

section Regions

variable {Y : Type*} [TopologicalSpace Y]

/-- The part of the triangulated space within `k` edges of the vertex `v`: the union of the
closed simplices of the triangulation `T` all of whose vertices are joined to `v` by a path of
at most `k` edges. -/
def vertexBall (T : TriangulationB Y) (v : Fin T.numVertices) (k : ℕ) : Set Y :=
  ⋃ s ∈ {s ∈ T.complex.faces | ∀ x ∈ s, (skeleton T.complex).edist v x ≤ k}, T.simplex s

/-- The set `U` lies in an open disk of the space `Y`: in an open subset of `Y` that is
homeomorphic to the plane. -/
def LiesInOpenDisk (U : Set Y) : Prop :=
  ∃ D : Set Y, IsOpen D ∧ U ⊆ D ∧ Nonempty (D ≃ₜ EuclideanSpace ℝ (Fin 2))

end Regions

variable {n : ℕ} {d : ℕ} {c : Set ℕ}

/-- The vertices of the component of the vertex `v` in the complex `K` that are farther than `k`
edges from `v` are joined to one another through such vertices: any two vertices that a path of
edges of `K` joins to `v`, and no path of at most `k` edges, are the ends of a path of edges of
`K` all of whose vertices are of this kind. What is left of the component of `v` in a
triangulated space outside the part within `k` edges of `v` is then connected: that part
encloses no hole. The vertices of the other components, which no path joins to `v`, do not
enter. -/
def IsConnectedBeyond (K : AbstractSimplicialComplex (Fin n)) (v : Fin n) (k : ℕ) : Prop :=
  ((skeleton K).induce
    {x | (skeleton K).Reachable v x ∧ (k : ℕ∞) < (skeleton K).edist v x}).Preconnected

/-- The region `A`, a set of sites of the complex `K`, together with its nearest neighbours:
the sites that lie in the closed star of a site of `A`. -/
noncomputable def starNeighbourhood {K : AbstractSimplicialComplex (Fin n)}
    (A : Finset (sites c K)) : Finset (sites c K) :=
  A.biUnion fun t => starSites c K (t : Finset (Fin n))

open Classical in
/-- The Hamiltonian of the region `B`, a set of sites of the complex `K`, for the schema `S`:
the sum of the terms of the simplices whose closed star lies in `B`. It is the part of the
Hamiltonian of `K` made of the terms that act only on qudits of `B`. -/
noncomputable def HamiltonianSchema.regionHamiltonian (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) (B : Finset (sites c K)) :
    EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d) :=
  ∑ s ∈ Finset.univ.filter fun s : Finset (Fin n) => starSites c K s ⊆ B,
    localOpOn (starSites c K s) (S.localTerm K s)

/-- The Hamiltonian `H` that the schema `S` gives the triangulation `T` satisfies the two
axioms of topological quantum order up to the scale `Lstar`. The axioms are asked of the
regions about the vertices that lie in an open disk and enclose no hole: for every vertex `v`
and every radius `r ≤ Lstar` for which the part of the space within `r` edges of `v` lies in an
open disk and the vertices of the component of `v` farther than `r` edges from `v` are joined
to one another through such vertices, the region `A` of the sites within `r` edges of `v` has
two properties. TQO1, error correction: every operator on `A` is a multiple of the identity on
the ground space of `H`, after compression. TQO2, homogeneity of the ground states: an operator
on `A` annihilates the ground space of `H` exactly when it annihilates the ground space of the
Hamiltonian of the region made of `A` and its nearest neighbours. -/
def HamiltonianSchema.IsTQO (S : HamiltonianSchema d c) {Y : Type*} [TopologicalSpace Y]
    (T : TriangulationB Y) (Lstar : ℝ) : Prop :=
  ∀ (v : Fin T.numVertices) (r : ℕ), (r : ℝ) ≤ Lstar → LiesInOpenDisk (vertexBall T v r) →
    IsConnectedBeyond T.complex v r →
    IsTQO1 (groundSpace (S.hamiltonian T.complex)) (siteDisk c T.complex v r) ∧
      IsTQO2 (groundSpace (S.hamiltonian T.complex))
        (groundSpace (S.regionHamiltonian T.complex
          (starNeighbourhood (siteDisk c T.complex v r))))
        (siteDisk c T.complex v r)

/-- The Hamiltonian schema `S` is *stable*: every Hamiltonian that it gives a triangulation of
a closed surface satisfies the two axioms of topological quantum order of Bravyi, Hastings and
Michalakis, up to a scale that grows like a power of the number of vertices. There are
constants `a > 0` and `α > 0` such that, for every triangulation `T` of a closed surface with
`N` vertices, every vertex `v` and every radius `r ≤ a N ^ α` for which the part of the surface
within `r` edges of `v` lies in an open disk and encloses no hole, the region `A` of the sites
within `r` edges of `v` has two properties. TQO1, error correction: every operator on `A` is a
multiple of the identity on the ground space of the Hamiltonian `H` of `T`, after compression.
TQO2, homogeneity of the ground states: an operator on `A` annihilates the ground space of `H`
exactly when it annihilates the ground space of the sum of the terms of `H` that act only on
`A` and its nearest neighbours.

The property is stated for every Hamiltonian schema; the source asks it of the topological
ones. A closed surface is a compact Hausdorff space with an atlas of charts in the plane; it
need not be connected. The regions stand for the square blocks of Bravyi, Hastings and
Michalakis: the part of the surface within `r` edges of `v` is asked to lie in an open disk and
to enclose no hole, the vertices of the component of `v` farther than `r` edges from `v` being
joined to one another through such vertices. The ground space is the eigenspace of the smallest
eigenvalue, and the local ground space of a region is that of the sum of the terms whose closed
star lies in the region or among its nearest neighbours.

See more: rowell-wang-math-tqc p.29
See more: rowell-wang-math-tqc p.28
See more: rowell-wang-math-tqc p.29
Convention: stated for every Hamiltonian schema: the source's hypothesis that it is topological is dropped, a generalisation; the surface need not be connected; the regions are vertex balls of radius at most `a N ^ α` that lie in an open disk and enclose no hole in the component of their centre. -/
def HamiltonianSchema.IsStable (S : HamiltonianSchema d c) : Prop :=
  ∃ a > (0 : ℝ), ∃ α > (0 : ℝ), ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (T : TriangulationB Y),
    S.IsTQO T (a * (T.numVertices : ℝ) ^ α)

end Quantum
