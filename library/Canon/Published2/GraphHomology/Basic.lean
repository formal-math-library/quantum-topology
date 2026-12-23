import Canon.Lemmas.Links2.GraphHomology.Chains

/-!
# Chains and cycles of a graph

The cellular chain complex of a graph, with coefficients in a commutative ring `R`.  The graph is a
`LinkGraph V L`, given by its oriented edges, two for each edge.

## Main definitions

* `Published2.GraphHomology.chains R Γ`: the chains of degree one.
* `Published2.GraphHomology.pathChain R Γ p`: the chain of an edge path.
* `Published2.GraphHomology.boundary R Γ`: the boundary map to the chains of degree zero.
* `Published2.GraphHomology.cycles R Γ`: the cycles, the first homology of the graph.
-/

open Finsupp

noncomputable section

namespace Published2.GraphHomology

variable {V L : Type*} (R : Type*) [CommRing R] (Γ : LinkGraph V L)

/-- The cellular chains of degree one of the graph `Γ` with coefficients in `R`: the functions `c`
on the oriented edges, zero on all but finitely many of them, that change their sign when an edge is
reversed.  Such a function stands for the sum `∑ c(e) e` over the edges, each with one of its two
orientations.

Original citation: Hatcher, Algebraic Topology, Section 2.2.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §9, case n = 1 after (1.71) -/
def chains : Submodule R (L → R) where
  carrier := {c | c.support.Finite ∧ ∀ e, c (Γ.reverse e) = -c e}
  zero_mem' := by simp
  add_mem' hc hd := ⟨(hc.1.union hd.1).subset (Function.support_add _ _), fun e => by
    simp [hc.2 e, hd.2 e, add_comm]⟩
  smul_mem' r c hc := ⟨hc.1.subset (Function.support_const_smul_subset r c), fun e => by
    simp [hc.2 e]⟩

open Classical in
/-- The chain of an edge path `p`: the sum of its oriented edges.  Its value at an oriented edge is
the number of times that `p` runs over the edge minus the number of times that it runs over the
reverse of the edge.

Original citation: Hatcher, Algebraic Topology, Section 2.2.
See more: Wikipedia, Graph homology -/
def pathChain (p : List L) : chains R Γ :=
  ⟨fun e => (p.count e : R) - p.count (Γ.reverse e), finite_support_count_sub_count p, fun e => by
    simp [Γ.reverse_reverse]⟩

/-- The boundary map of the graph `Γ`, from its chains of degree one to its chains of degree zero,
the functions on the vertices: the boundary of an oriented edge is its end minus its start.  So the
value at a vertex of the boundary of a chain `c` is the sum of `c` over the oriented edges that end
there, and minus its sum over those that start there.

Original citation: Hatcher, Algebraic Topology, Section 2.2.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §9, case n = 1 after (1.71) -/
def boundary : chains R Γ →ₗ[R] V → R where
  toFun c x := ∑ᶠ (e) (_ : Γ.target e = x), c.1 e
  map_add' c d := funext fun x => finsum_target_add c.2.1 d.2.1 x
  map_smul' r c := funext fun x => finsum_target_smul c.2.1 r x

/-- The cycles of the graph `Γ`: the chains of degree one with boundary zero.  A graph has no cells
of degree two, so this module is its first homology.

Original citation: Hatcher, Algebraic Topology, Section 2.2.
See more: Møller, From singular chains to Alexander Duality, Ch. 1 §9, case n = 1 after (1.71) -/
def cycles : Submodule R (L → R) :=
  (LinearMap.ker (boundary R Γ)).map (chains R Γ).subtype

end Published2.GraphHomology
