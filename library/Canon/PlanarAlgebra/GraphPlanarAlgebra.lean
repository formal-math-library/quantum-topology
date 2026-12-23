/-
The planar algebra of a bipartite graph, after V. F. R. Jones.
-/
import Canon.PlanarAlgebra.Shaded.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Sigma

/-!
# The planar algebra of a bipartite graph

For a bipartite graph with positive weights on its vertices the space of colour `(ε, k)` consists
of the functions on loops of length `2k` which start in the part `ε`. A tangle in standard form
acts by a state sum: regions carry vertices, strings carry edges, and every extremum contributes
the square root of the ratio of the weights of its two regions.

A state is recorded through the rows that it induces between consecutive slices. A row is the
vertex of the far-left region followed by the edges on the strands met from left to right, each
crossed from left to right. Slices only change the rows where they sit, so compatible rows are the
same thing as assignments to regions and strings.

## Main definitions

* `BipartiteMultigraph`: bipartite graphs with multiple edges.
* `BipartiteMultigraph.IsPerronFrobenius`: positive eigenvectors of the adjacency matrix.
* `BipartiteMultigraph.IsSpinVector`: positive weights on the vertices.
* `BipartiteMultigraph.Loop`: based loops, the basis of the graph planar algebra.
* `BipartiteMultigraph.planarAlgebra`: the operations of the graph planar algebra.
-/

universe u

open scoped ComplexConjugate
open ShadedPlanar

/-- A bipartite graph with multiple edges on the vertex type `V`: the number of edges between any
two vertices, and the side of every vertex (`false` for `+`, `true` for `-`); edges only join
vertices on different sides. Neither finiteness nor connectedness is part of the notion; both are
hypotheses where they are used.

See more: jones-penneys-embedding-theorem-finite p.12 -/
structure BipartiteMultigraph (V : Type u) where
  /-- The number of edges joining two vertices. -/
  adj : V → V → ℕ
  /-- Edges have no direction. -/
  adj_comm : ∀ v w, adj v w = adj w v
  /-- The side of a vertex. -/
  side : V → Bool
  /-- Edges join vertices on different sides. -/
  side_ne : ∀ v w, adj v w ≠ 0 → side v ≠ side w

namespace BipartiteMultigraph

variable {V : Type u} (G : BipartiteMultigraph V)

/-- The simple graph of adjacent vertices, used to speak of connectedness: two vertices are
adjacent when some edge joins them.

See more: standard textbooks -/
def simpleGraph : SimpleGraph V where
  Adj v w := G.adj v w ≠ 0
  symm := ⟨fun v w h => by rwa [G.adj_comm w v]⟩
  loopless := ⟨fun v h => G.side_ne v v h rfl⟩

/-- The pair `(δ, lam)` is a Perron–Frobenius pair of the graph: `lam` has strictly positive
entries and is an eigenvector of the adjacency matrix with eigenvalue `δ > 0`.

See more: standard textbooks
Convention: the eigenvalue is characterised by the positivity of its eigenvector, which for a finite connected graph is equivalent to its being the largest one; as usual any positive eigenvector is a Perron–Frobenius eigenvector, which for such a graph is unique up to scaling. -/
def IsPerronFrobenius [Fintype V] (δ : ℝ) (lam : V → ℝ) : Prop :=
  0 < δ ∧ (∀ v, 0 < lam v) ∧ ∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v

/-- A spin vector of a graph: a positive weight on every vertex. -/
def IsSpinVector (lam : V → ℝ) : Prop :=
  ∀ v, 0 < lam v

/-- An edge traversed in one of its two directions. -/
@[ext]
structure Dart where
  /-- The vertex at which it starts. -/
  src : V
  /-- The vertex at which it ends. -/
  dst : V
  /-- Which of the edges between the two vertices it is. -/
  index : Fin (G.adj src dst)

variable {G}

/-- The same edge traversed in the other direction. -/
def Dart.rev (d : G.Dart) : G.Dart :=
  ⟨d.dst, d.src, d.index.cast (G.adj_comm d.src d.dst)⟩

theorem Dart.rev_rev (d : G.Dart) : d.rev.rev = d := by
  cases d
  rfl

/-- An edge path from one vertex to another. -/
def IsPath : V → List G.Dart → V → Prop
  | v, [], w => v = w
  | v, d :: l, w => d.src = v ∧ IsPath d.dst l w

theorem IsPath.append {u v w : V} {l l' : List G.Dart} (h : IsPath u l v) (h' : IsPath v l' w) :
    IsPath u (l ++ l') w := by
  induction l generalizing u with
  | nil => cases h; exact h'
  | cons d l ih => exact ⟨h.1, ih h.2⟩

theorem IsPath.reverse {v w : V} {l : List G.Dart} (h : IsPath v l w) :
    IsPath w (l.reverse.map Dart.rev) v := by
  induction l generalizing v with
  | nil => exact h.symm
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := h
    rw [List.reverse_cons, List.map_append]
    exact (ih hl).append ⟨rfl, hd⟩

variable (G)

/-- A row of strands: the vertex of the far-left region and the edges on the strands, from left
to right. -/
abbrev Row : Type u :=
  V × List G.Dart

/-- A row is a loop of colour `c`: its vertex is on the side `c.1` and its `2 * c.2` edges form a
closed path at this vertex. -/
def IsLoop (c : Colour) (r : G.Row) : Prop :=
  G.side r.1 = c.1 ∧ r.2.length = 2 * c.2 ∧ IsPath r.1 r.2 r.1

/-- The loops of colour `(ε, k)`: closed edge paths of length `2k` based at a vertex on the
side `ε`.

See more: jones-penneys-embedding-theorem-finite p.12 -/
def Loop (c : Colour) : Type u :=
  {r : G.Row // G.IsLoop c r}

variable {G}

/-- The loop traversed backwards. -/
def Loop.reverse {c : Colour} (l : G.Loop c) : G.Loop c :=
  ⟨(l.1.1, l.1.2.reverse.map Dart.rev), l.2.1, by simpa using l.2.2.1, l.2.2.2.reverse⟩

/-- The vertex of the region with `p` strands on its left in a row. -/
def vertexAt (r : G.Row) (p : ℕ) : V :=
  ((r.2.take p).getLast?.map Dart.dst).getD r.1

open Classical in
/-- A function on loops as a function on all rows, zero off the loops. -/
noncomputable def extend {c : Colour} (f : G.Loop c → ℂ) (r : G.Row) : ℂ :=
  if h : G.IsLoop c r then f ⟨r, h⟩ else 0

variable [Fintype V] (lam : V → ℝ) {ι : Type} {X : ι → Colour} (x : ∀ i, G.Loop (X i) → ℂ)

open Classical in
/-- The effect of one slice on the sums of weights `Ψ` of partial states, indexed by the row below
the slice; the result is indexed by the row `r` above it.

* A minimum needs the two new strands to carry one edge; it is weighted by the square root of the
  weight of the region above it over that of the region below it.
* A maximum sums over the edge on the two strands which it closes; it is weighted by the square
  root of the weight of the region below it over that of the region above it.
* A disc is weighted by the value of its argument on the loop read along its top edge. -/
noncomputable def sliceStep (g : Slice ι) (Ψ : G.Row → ℂ) (r : G.Row) : ℂ :=
  match g with
  | Slice.min p =>
    match r.2.drop p with
    | d :: e :: rest =>
      if e = d.rev then
        (Real.sqrt (lam d.dst / lam d.src) : ℂ) * Ψ (r.1, r.2.take p ++ rest)
      else 0
    | _ => 0
  | Slice.max p =>
    ∑ e : Σ w : V, Fin (G.adj (vertexAt r p) w),
      (Real.sqrt (lam e.1 / lam (vertexAt r p)) : ℂ) *
        Ψ (r.1, r.2.take p ++
          [⟨vertexAt r p, e.1, e.2⟩, Dart.rev ⟨vertexAt r p, e.1, e.2⟩] ++ r.2.drop p)
  | Slice.disc p i =>
    extend (x i) (vertexAt r p, (r.2.drop p).take (2 * (X i).2)) *
      Ψ (r.1, r.2.take p ++ r.2.drop (p + 2 * (X i).2))

/-- The sum of the weights of the states of a list of slices, read upwards, as a function of the
row at the top. At the bottom there is no strand. -/
noncomputable def stateSum (w : List (Slice ι)) : G.Row → ℂ :=
  w.foldl (fun Ψ g => sliceStep lam x g Ψ) fun r => if r.2.isEmpty then 1 else 0

variable (G)

/-- The operations of the graph planar algebra of `G` with vertex weights `lam`. The space of a
colour is the space of functions on its loops, a basis loop being the function which is one there
and zero elsewhere. A tangle in standard form sends functions on the loops of its input discs to
the function whose value on a loop is the sum, over the states with this loop on the output disc,
of the weights of the extrema times the values of the arguments on the loops at the input discs.
The adjoint of a function takes at a loop the conjugate of the value at the reversed loop.

The weights are the spin vector and are positive. Finiteness of the graph is the finiteness of its
vertex type; connectedness is not used in the definition. In the bases rescaled by
`(λ(base)/λ(middle))^(1/2)` this is the form with half the points at the bottom of every disc.

See more: jones-penneys-embedding-theorem-finite p.21
See more: jones-penneys-embedding-theorem-finite p.20
See more: jones-morrison-snyder-index-5 p.17
Convention: the data of the action formula on tangles in standard form and of ∗; isotopy invariance and the laws are the source's theorem, not fields. All points on top edges; an extremum weighs (λ(w)/λ(v))^(1/2), w inside the bend, v outside; any spin vector allowed, λ Perron–Frobenius giving one loop value. -/
noncomputable def planarAlgebra (lam : V → ℝ) (_hlam : IsSpinVector lam) :
    Operations fun c => G.Loop c → ℂ where
  act T x l := stateSum lam x T.word l.1
  star f l := conj (f l.reverse)

end BipartiteMultigraph
