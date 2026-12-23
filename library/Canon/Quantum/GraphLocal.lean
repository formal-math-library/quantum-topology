import Canon.Quantum.SiteOperator
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Local operators of a many-body quantum system on a graph

A many-body quantum system on a graph `Γ` has a finite family of sites, each a vertex or an edge
of `Γ`, with a finite set `L i` of basis states at the site `i`. Its Hilbert space
`EuclideanSpace ℂ (∀ i, L i)` is the tensor product of the local spaces `ℂ ^ L i`. An operator
is `k`-local when it acts only on the tensor factors of the sites in a disk of radius `k` about
some vertex, for the metric on the vertices in which every edge has length `1`.

## Main definitions

* `Quantum.siteVertices`: the vertices of a site.
* `Quantum.disk`: the sites all of whose vertices are at distance at most `k` from a vertex.
* `Quantum.IsGraphLocal`: the `k`-local operators.
-/

namespace Quantum

variable {V : Type*} (Γ : SimpleGraph V) {ι : Type*} [Fintype ι]

/-- The vertices of a site of the graph `Γ`: the site itself when it is a vertex, and its two
endpoints when it is an edge. -/
def siteVertices : V ⊕ Γ.edgeSet → Set V
  | .inl x => {x}
  | .inr e => {x | x ∈ (e : Sym2 V)}

open Classical in
/-- The disk of radius `k` about the vertex `v` of the graph `Γ`, among the sites `pos i`: the
set of the sites all of whose vertices are at distance at most `k` from `v`, for the metric on
the vertices in which every edge has length `1` and vertices joined by no path are at infinite
distance. -/
noncomputable def disk (pos : ι → V ⊕ Γ.edgeSet) (v : V) (k : ℕ) : Finset ι :=
  Finset.univ.filter fun i => ∀ x ∈ siteVertices Γ (pos i), Γ.edist v x ≤ k

variable [DecidableEq ι] {L : ι → Type*} [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]

/-- An operator `O` of a many-body quantum system on the graph `Γ` is `k`-local. The system has
the finite set `L i` of basis states at the site `pos i`, a vertex or an edge of `Γ`, and its
Hilbert space `EuclideanSpace ℂ (∀ i, L i)` is the tensor product of the local spaces `ℂ ^ L i`.
The disk of radius `k` about a vertex `v` is the set of the sites all of whose vertices, the
site itself for a vertex and the two endpoints for an edge, are at distance at most `k` from
`v` in the metric in which every edge has length `1`. The operator is `k`-local when, for some
vertex `v` and the disk `D` of radius `k` about `v`, it is `A ⊗ Id` for an operator `A` on the
tensor product of the factors in `D`: it is the identity on every local factor outside `D`.

See more: rowell-wang-math-tqc p.27
See more: rowell-wang-math-tqc p.27
Convention: the sites form a finite family `pos`, the source's set of sites being an injective one; the local space at the site `i` is `ℂ ^ L i`, with basis `L i`; vertices joined by no path are at infinite distance; the graph need not be finite; `k = 0` is allowed, the source taking `k > 0`. -/
def IsGraphLocal (pos : ι → V ⊕ Γ.edgeSet) (k : ℕ)
    (O : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) : Prop :=
  ∃ v : V, ∃ A : Matrix (∀ i : disk Γ pos v k, L i) (∀ i : disk Γ pos v k, L i) ℂ,
    O = localOpOn (disk Γ pos v k) A

end Quantum
