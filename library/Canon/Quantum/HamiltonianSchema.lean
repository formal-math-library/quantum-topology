import Canon.Quantum.LocalHamiltonian
import Canon.Triangulation.Basic
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Hamiltonian schemas

A Hamiltonian schema is a rule that gives a quantum system to every triangulation of a surface:
qudits `ℂ ^ d` sit on simplices of the triangulation, the Hilbert space is their tensor product,
with the product states of basis vectors as its basis, and the Hamiltonian is built from the
triangulation. The rule is asked to be local, the Hamiltonian being a sum of terms that are read
off the neighbourhood of one simplex, and uniform, all the Hamiltonians being `k`-local for one
`k`.

Here a triangulation enters through its simplicial complex `K`, one of Mathlib's abstract
simplicial complexes on the vertices `0, …, n - 1`, and the surfaces are closed, as in
Rowell–Wang: `K` triangulates a closed surface when its realisation is locally a plane
(`Quantum.IsSurfaceComplex`), and a schema has no terms on the other complexes. The
qudits sit on the simplices whose number of vertices lies in a set `c`: `c = {2}` puts one qudit
on each edge, `c = {1, 2}` one on each vertex and each edge. The neighbourhood of a simplex `s`
is its closed star, the simplices `t` for which `t ∪ s` is a simplex, and the term of `s` is a
matrix on the configurations of the qudits in the closed star of `s`, tensored with the identity
on the other qudits (`Quantum.localOpOn`). Distances between vertices are counted in edges: an
operator is `k`-local when it acts only on the qudits in the disk of radius `k` about a vertex,
and a Hamiltonian is `k`-local when it is a sum of such operators. For qudits on vertices and
edges these are the `k`-local Hamiltonians of the system on the graph of the vertices and edges
of `K` (`Quantum.IsLocalHamiltonian`).

## Main definitions

* `Quantum.IsSurfaceComplex`: the complexes of the triangulations of closed surfaces.
* `Quantum.sites`: the simplices that carry a qudit.
* `Quantum.starSites`: the sites in the closed star of a simplex.
* `Quantum.IsStarIso`: a map of vertices that is an isomorphism between two closed stars.
* `Quantum.IsSiteLocal`: the `k`-local Hamiltonians on the qudits of a complex.
* `Quantum.HamiltonianSchema`: the Hamiltonian schemas.
* `Quantum.HamiltonianSchema.hamiltonian`: the Hamiltonian that a schema gives a complex.
-/

namespace Quantum

variable {n m : ℕ}

/-- The finite simplicial complex `K` triangulates a closed surface: its realisation
(`AbstractSimplicialComplex.stdRealization`) has an atlas of charts in the plane. The
realisation is compact and Hausdorff, so it is then a closed surface, not asked to be connected,
which `K` triangulates by the identity map; the complex of every triangulation of a closed
surface is of this kind. -/
def IsSurfaceComplex (K : AbstractSimplicialComplex (Fin n)) : Prop :=
  Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2)) K.stdRealization)

open Classical in
/-- The sites of a finite simplicial complex `K`, for a set `c` of numbers of vertices: the
simplices of `K`, non-empty sets of vertices, whose number of vertices lies in `c`. They are
the simplices that carry a qudit: the vertices for `c = {1}`, the edges for `c = {2}`, the triangles for `c = {3}`. -/
noncomputable def sites (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n)) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter fun t => t.Nonempty ∧ t ∈ K.faces ∧ t.card ∈ c

open Classical in
/-- The sites in the closed star of a set `s` of vertices of `K`: the sites `t` such that
`t ∪ s` is a simplex of `K`. For a simplex `s` they are the sites that are faces of a simplex
containing `s`. -/
noncomputable def starSites (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (s : Finset (Fin n)) : Finset (sites c K) :=
  Finset.univ.filter fun t => (t : Finset (Fin n)) ∪ s ∈ K.faces

/-- The graph of the vertices and edges of a simplicial complex `K`: two vertices are adjacent
when they are distinct and span an edge of `K`. -/
def skeleton (K : AbstractSimplicialComplex (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ {a, b} ∈ K.faces
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- The disk of radius `k` about the vertex `v`, among the sites of `K`: the sites all of whose
vertices are at distance at most `k` from `v`, each edge of `K` having length `1` and vertices
joined by no path of edges being at infinite distance. -/
noncomputable def siteDisk (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n)) (v : Fin n)
    (k : ℕ) : Finset (sites c K) :=
  Finset.univ.filter fun t => ∀ x ∈ (t : Finset (Fin n)), (skeleton K).edist v x ≤ k

/-- The operator `H` on the qudits of `K` is a `k`-local Hamiltonian: it is the sum `∑ j, h j`
of finitely many operators `h j`, each of them `k`-local. An operator is `k`-local when, for some
vertex `v` of `K`, it is `A ⊗ Id` for an operator `A` on the qudits in the disk of radius `k`
about `v`: it acts only on the qudits of the sites all of whose vertices are within `k` edges of
`v`, and is the identity on the others. The vertex may change from one summand to the next, so
that `H` itself need not be a `k`-local operator. -/
def IsSiteLocal (d : ℕ) (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n)) (k : ℕ)
    (H : EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d)) :
    Prop :=
  ∃ (N : ℕ) (h : Fin N → EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ]
      EuclideanSpace ℂ (sites c K → Fin d)),
    (∀ j, ∃ (v : Fin n) (A : Matrix (siteDisk c K v k → Fin d) (siteDisk c K v k → Fin d) ℂ),
      h j = localOpOn (siteDisk c K v k) A) ∧ H = ∑ j, h j

/-- The map `f` of vertices is an isomorphism from the closed star of `s` in `K` onto the closed
star of the image of `s` in `K'`. The vertices of the closed star of `s` are the `v` for which
`s` with `v` added is a simplex. The map is injective on them; every vertex of the closed star
of the image of `s` is the image of one of them; and a set `t` of them spans, together with
`s`, a simplex of `K` exactly when the image of `t` spans, together with the image of `s`, a
simplex of `K'`. -/
def IsStarIso (K : AbstractSimplicialComplex (Fin n)) (K' : AbstractSimplicialComplex (Fin m))
    (s : Finset (Fin n)) (f : Fin n → Fin m) : Prop :=
  Set.InjOn f {v | insert v s ∈ K.faces} ∧
    (∀ w, insert w (s.image f) ∈ K'.faces → ∃ v, insert v s ∈ K.faces ∧ f v = w) ∧
    ∀ t : Finset (Fin n), (∀ v ∈ t, insert v s ∈ K.faces) →
      (t ∪ s ∈ K.faces ↔ t.image f ∪ s.image f ∈ K'.faces)

/-- The sum, over all sets `s` of vertices of `K`, of the operators `h s ⊗ Id`, for a family of
matrices `h s` on the configurations of the qudits in the closed star of `s`: the operator
`h s ⊗ Id` acts by `h s` on these qudits and as the identity on the others. -/
noncomputable def sumLocalTerms (d : ℕ) (c : Set ℕ) (K : AbstractSimplicialComplex (Fin n))
    (h : ∀ s : Finset (Fin n), Matrix (starSites c K s → Fin d) (starSites c K s → Fin d) ℂ) :
    EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d) :=
  ∑ s : Finset (Fin n), localOpOn (starSites c K s) (h s)

/-- A *Hamiltonian schema* of local dimension `d`, with a qudit `ℂ ^ d` on each simplex whose
number of vertices lies in `c`: a rule that gives every triangulation of a closed surface a
quantum system. A triangulation enters through its complex `K`, one with
`Quantum.IsSurfaceComplex K`. The Hilbert space of the system is the tensor product
`EuclideanSpace ℂ (sites c K → Fin d)` of the qudits of `K`, with the configurations as basis,
and its Hamiltonian is the sum over the simplices `s` of `K` of the terms `localTerm K s ⊗ Id`.
The field `localTerm` is written as a function of every complex and has the value `0` on those
that triangulate no closed surface, so a schema is determined by what it does on triangulations.

The rule is local: the term of `s` is a Hermitian matrix on the qudits of the closed star of
`s`, and two simplices whose closed stars are isomorphic, in one triangulation or in two, have
the same term, read through the isomorphism. The rule is uniform: for one `k > 0` all the
Hamiltonians are `k`-local (`Quantum.IsSiteLocal`), sums of operators that each act only on the
qudits in a disk of radius `k` about a vertex, the sites all of whose vertices are within `k`
edges of it. For qudits on vertices and edges these are the `k`-local Hamiltonians
(`Quantum.IsLocalHamiltonian`) of the system on the graph of the vertices and edges of the
complex. Terms on closed stars are `1`-local, so the second law follows from the shape of the
terms; it is kept as a law of the rule.

See more: rowell-wang-math-tqc p.28
See more: rowell-wang-math-tqc p.28
See more: rowell-wang-math-tqc p.27
Convention: closed surfaces (§4.6.2), maybe disconnected, as complexes on 0, …, n - 1; simplices are non-empty, so ∅ has no term; default term 0 off simplices and surfaces; regular neighbourhood = closed star; qudits on simplices of size in c; k-local = a sum of operators on radius-k disks (Def 4.5). -/
structure HamiltonianSchema (d : ℕ) (c : Set ℕ) where
  /-- The term of the set `s` of vertices of `K`: a matrix on the configurations of the qudits
  in the closed star of `s`. -/
  localTerm : ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)),
    Matrix (starSites c K s → Fin d) (starSites c K s → Fin d) ℂ
  /-- The terms are Hermitian. -/
  isHermitian_localTerm : ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (s : Finset (Fin n)), (localTerm K s).IsHermitian
  /-- Only a simplex, a non-empty set of vertices that is a face, has a term: the empty set, whose
  closed star would be all of `K`, has none, so every term is that of a simplex of some
  dimension. -/
  localTerm_eq_zero : ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (s : Finset (Fin n)),
    ¬(s.Nonempty ∧ s ∈ K.faces) → localTerm K s = 0
  /-- The domain: a complex that triangulates no closed surface has no terms. -/
  localTerm_eq_zero_of_not_isSurfaceComplex : ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (s : Finset (Fin n)), ¬IsSurfaceComplex K → localTerm K s = 0
  /-- Locality: for triangulations `K` and `K'` of closed surfaces, an isomorphism `f` from the
  closed star of `s` in `K` onto the closed star of the image of `s` in `K'` carries the term
  of `s` to the term of its image. The entries of the two terms agree at configurations that
  correspond: `x'` and `y'` take at the image of each site the values of `x` and `y` at that
  site. -/
  localTerm_eq_of_isStarIso : ∀ {n m : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (K' : AbstractSimplicialComplex (Fin m)) (s : Finset (Fin n)) (f : Fin n → Fin m),
    IsSurfaceComplex K → IsSurfaceComplex K' → IsStarIso K K' s f →
    ∀ (x y : starSites c K s → Fin d) (x' y' : starSites c K' (s.image f) → Fin d),
      (∀ (t : starSites c K s) (t' : starSites c K' (s.image f)),
        (t' : Finset (Fin m)) = (t : Finset (Fin n)).image f → x' t' = x t ∧ y' t' = y t) →
      localTerm K' (s.image f) x' y' = localTerm K s x y
  /-- Uniformity: for one `k > 0`, the Hamiltonian of every triangulation of a closed surface
  is `k`-local. -/
  exists_isSiteLocal : ∃ k : ℕ, 0 < k ∧ ∀ {n : ℕ} (K : AbstractSimplicialComplex (Fin n)),
    IsSurfaceComplex K → IsSiteLocal d c K k (sumLocalTerms d c K (localTerm K))

/-- The Hamiltonian that a Hamiltonian schema gives the simplicial complex `K`: the sum of the
terms `localTerm K s ⊗ Id` of the schema, an operator on the tensor product of the qudits of
`K`. For a triangulation `T` of a closed surface (`TriangulationB`), `K` is the complex
`T.complex`; for a complex that triangulates no closed surface the value is `0`. -/
noncomputable def HamiltonianSchema.hamiltonian {d : ℕ} {c : Set ℕ} (S : HamiltonianSchema d c)
    (K : AbstractSimplicialComplex (Fin n)) :
    EuclideanSpace ℂ (sites c K → Fin d) →L[ℂ] EuclideanSpace ℂ (sites c K → Fin d) :=
  sumLocalTerms d c K (S.localTerm K)

end Quantum
