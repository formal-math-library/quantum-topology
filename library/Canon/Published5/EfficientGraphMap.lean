/-
Efficient graph maps: train-track representatives of homeomorphisms of punctured surfaces.
-/
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# Efficient graph maps

A homeomorphism of a surface which permutes a finite set `A` of points is described, up to isotopy
relative to `A`, by what it does to a fat graph whose thickening is the complement of `A`: it is
homotopic there to a graph map, which takes every edge along an edge path of the graph.  Some of the
points of `A` may be surrounded by loops of the graph.  They form the peripheral subgraph, whose
edges are permuted.  On the other edges, the graph map is irreducible when its transition matrix is,
and efficient when its powers never turn back.

## Main definitions

* `Published5.IsPeripheral Γ P`: the half-edges in `P` form disjoint loops around punctures.
* `Published5.peripheralSubgraph Γ P`: the half-edges of these loops, in both directions.
* `Published5.RunsAlong Γ ψ g`: the map `ψ` of the thickened graph takes each half-edge `h` along
  the edge path `g h`.
* `Published5.iteratedPath Γ g k h`: the edge path of `h` under the `k`-th power of the graph map.
* `Published5.IsIrreducibleEfficient Γ A j P g φ`: the graph map `g` represents `φ`, and it is
  irreducible and efficient.
-/

open Set unitInterval

namespace Published5

variable (Γ : CombinatorialMap) {S : Type*} [TopologicalSpace S]

/-- The half-edges in `P` run, with the puncture on the left, along disjoint simple loops of the fat
graph that surround punctures of the thickened graph: `P` consists of whole boundary circles, it
contains at most one of the two half-edges of an edge, and at most one half-edge at every vertex. -/
def IsPeripheral (P : Set Γ.H) : Prop :=
  (∀ h ∈ P, Γ.facePerm h ∈ P) ∧ (∀ h ∈ P, Γ.opp h ∉ P) ∧
    ∀ h ∈ P, ∀ h' ∈ P, Γ.rot.SameCycle h h' → h = h'

/-- The half-edges of the *peripheral subgraph*, which consists of the loops in `P`.  They run along
these loops in both directions. -/
def peripheralSubgraph (P : Set Γ.H) : Set Γ.H :=
  {h | h ∈ P ∨ Γ.opp h ∈ P}

/-- The map `ψ` of the thickened fat graph takes every half-edge `h` with constant speed along the
edge path `g h`, which is not empty: it is a graph map. -/
def RunsAlong (ψ : Γ.surface → Γ.surface) (g : Γ.H → List Γ.H) : Prop :=
  ∀ h, g h ≠ [] ∧ ∀ (i : Fin (g h).length) (x s : I), (g h).length * (x : ℝ) = i + s →
    ψ (Γ.stripPoint h x 0) = Γ.stripPoint (g h)[i] s 0

/-- The edge path along which the `k`-th power of the graph map `g` takes the half-edge `h`. -/
def iteratedPath (g : Γ.H → List Γ.H) (k : ℕ) (h : Γ.H) : List Γ.H :=
  (List.flatMap g)^[k] [h]

/-- The graph map `g` of the fat graph `Γ` is an **irreducible and efficient representative of the
homeomorphism `φ` relative to the finite set `A`**, which `φ` permutes.  The homeomorphism `j`
identifies the thickened graph with the complement of `A`, so that `Γ` is a spine of the punctured
surface, and every vertex of `Γ` has valence at least three.  On the punctured surface `φ` is
homotopic to a map that takes each half-edge `h` along the edge path `g h`.  The loops in `P` around
some of the punctures form the peripheral subgraph, whose edges are permuted.  On the other edges
`g` is *irreducible*, which means that its transition matrix is, and *efficient*, which means that
no power of `g` backtracks.

Convention: `P` has loops around some punctures only, and may be empty, since a spine has no disjoint loops around all of them; the graph map is only asked to be homotopic to `φ` on the punctured surface; the source takes the one that it gets by collapsing the strips and discs of a fibred surface that carries `φ`, which is homotopic to `φ` as well; as after the moves of the source, no vertex has valence one or two, and edges that a power of `g` takes into the loops have been absorbed into them; if the punctures are already missing from `S`, then `A` is empty.

See more: M. Bestvina and M. Handel, Train-tracks for surface homeomorphisms, Topology 34 (1995), 109-140, §§1, 3 -/
structure IsIrreducibleEfficient (A : Finset S) (j : Γ.surface ≃ₜ ((A : Set S)ᶜ : Set S))
    (P : Set Γ.H) (g : Γ.H → List Γ.H) (φ : S ≃ₜ S) : Prop where
  /-- Every vertex has valence at least three. -/
  valence : ∀ h, Γ.rot h ≠ h ∧ Γ.rot (Γ.rot h) ≠ h
  /-- Away from the punctures `φ` is homotopic to a map that takes the edges along `g`. -/
  represents : ∃ (ψ : C(Γ.surface, Γ.surface)) (H : C(I × Γ.surface, ((A : Set S)ᶜ : Set S))),
    RunsAlong Γ ψ g ∧ (∀ z, (H (0, z) : S) = φ (j z)) ∧ ∀ z, H (1, z) = j (ψ z)
  /-- The set `P` consists of loops around punctures. -/
  isPeripheral : IsPeripheral Γ P
  /-- The graph map permutes the half-edges of the peripheral subgraph. -/
  permutes : ∃ e : Equiv.Perm (peripheralSubgraph Γ P),
    ∀ h : peripheralSubgraph Γ P, g h = [(e h : Γ.H)]
  /-- Outside the peripheral subgraph, some power of `g` takes a given edge across another one. -/
  irreducible : ∀ h ∉ peripheralSubgraph Γ P, ∀ h' ∉ peripheralSubgraph Γ P,
    ∃ k > 0, h' ∈ iteratedPath Γ g k h ∨ Γ.opp h' ∈ iteratedPath Γ g k h
  /-- Outside the peripheral subgraph, no power of `g` makes the image of an edge turn back. -/
  noBacktracking : ∀ k, ∀ h ∉ peripheralSubgraph Γ P,
    (iteratedPath Γ g k h).IsChain fun a b => b ≠ Γ.opp a

end Published5
