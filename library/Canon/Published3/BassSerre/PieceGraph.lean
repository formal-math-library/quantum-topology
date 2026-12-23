/-
The graph of the pieces over two subsets of a space, the Bass–Serre tree of a splitting.
-/
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# The graph of the pieces over two sets

A map `p : E → X` and two subsets `A` and `B` of `X` give a graph.  Its vertices are the pieces of
`E` over `A` and over `B`, its edges the pieces over `A ∩ B`.  When `p` is the universal covering of
a space that is the union of the open sets `A` and `B`, the graph is the Bass–Serre tree of the
splitting of the fundamental group of `X` along `A ∩ B`.

## Main definition

* `Published3.BassSerre.pieceGraph p A B`.
-/

open Set

namespace Published3.BassSerre

/-- The **graph of the pieces** of `E` over the subsets `A` and `B` of `X`, for a map `p : E → X`.
It has a vertex for every path component of `p ⁻¹' A` and of `p ⁻¹' B`, and an edge for every path
component of `p ⁻¹' (A ∩ B)`; the edge joins the component over `A` and the component over `B` that
contain it.  For the universal covering `p` of a space that is the union of the open sets `A` and
`B` it is the Bass–Serre tree of the splitting of the fundamental group along `A ∩ B`.

See more: standard notion (Diekert, Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297; Druţu,
Kapovich, Geometric Group Theory, Definition 7.57 (after Scott, Wall, 1979)) -/
def pieceGraph {E X : Type*} [TopologicalSpace E] (p : E → X) (A B : Set X) :
    Graph (ZerothHomotopy (p ⁻¹' A) ⊕ ZerothHomotopy (p ⁻¹' B))
      (ZerothHomotopy (p ⁻¹' (A ∩ B))) where
  vertexSet := univ
  edgeSet := univ
  IsLink e v w := ∃ x : p ⁻¹' (A ∩ B), e = .mk x ∧
    s(v, w) = s(.inl (.mk ⟨x, x.2.1⟩), .inr (.mk ⟨x, x.2.2⟩))
  isLink_symm e _ := ⟨fun v w ⟨x, hx, h⟩ => ⟨x, hx, Sym2.eq_swap.trans h⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ v w v' w' ⟨x, rfl, h⟩ ⟨y, hxy, h'⟩
    obtain ⟨γ⟩ := Quotient.exact hxy
    have hA : (.mk ⟨x, x.2.1⟩ : ZerothHomotopy (p ⁻¹' A)) = .mk ⟨y, y.2.1⟩ :=
      ZerothHomotopy.sound (γ.map (continuous_inclusion fun _ hz => hz.1))
    have hB : (.mk ⟨x, x.2.2⟩ : ZerothHomotopy (p ⁻¹' B)) = .mk ⟨y, y.2.2⟩ :=
      ZerothHomotopy.sound (γ.map (continuous_inclusion fun _ hz => hz.2))
    rw [hA, hB, ← h'] at h
    aesop
  edge_mem_iff_exists_isLink e := by
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective e
    exact iff_of_true trivial ⟨_, _, x, rfl, rfl⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

end Published3.BassSerre
