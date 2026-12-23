import Canon.Lemmas.Links2.GraphHomology.Cycles
import Mathlib.LinearAlgebra.Trace

/-!
# The map on the homology of graphs that a map of graphs induces

A map of graphs runs along each edge over an edge path, `Published2.GraphMap`.

## Main definitions

* `Published2.GraphHomology.chainMap R f`: the map on chains of degree one.
* `Published2.GraphHomology.cycleMap R f`: the map on cycles, that is, on the first homology.
* `Published2.GraphHomology.lefschetzNumber R f`: the Lefschetz number of a map of a finite graph to
  itself, on the chains.
-/

noncomputable section

namespace Published2.GraphHomology

variable {V L W K : Type*} (R : Type*) [CommRing R] {Γ : LinkGraph V L} {Δ : LinkGraph W K}

open Classical in
/-- The map on the chains of degree one that a map of graphs `f` induces: it sends an oriented edge
`e` to the chain of the edge path `f(e)`.  The value at `k` of the image of a chain `c` is the sum
over all oriented edges `e` of `c(e)` times the number of times that `f(e)` runs over `k`.

See more: Friedl, Algebraic topology I-VI, Lemma 48.3 -/
def chainMap (f : GraphMap Γ Δ) : chains R Γ →ₗ[R] chains R Δ where
  toFun c := ⟨fun k => ∑ᶠ e, c.1 e * (f.onEdge e).count k, count_mem_chains f c.2⟩
  map_add' c d := Subtype.ext (funext fun k => finsum_add_mul_count f c.2.1 d.2.1 k)
  map_smul' r c := Subtype.ext (funext fun k => finsum_smul_mul_count f r c.2.1 k)

open Classical in
/-- The map on the cycles, the first homology, that a map of graphs `f` induces: the restriction of
the map on chains.

See more: Friedl, Algebraic topology I-VI, Lemma 48.3 -/
def cycleMap (f : GraphMap Γ Δ) : cycles R Γ →ₗ[R] cycles R Δ where
  toFun c := ⟨chainMap R f ⟨c.1, (mem_cycles.1 c.2).1⟩, count_mem_cycles f c.2⟩
  map_add' c d := Subtype.ext (funext fun k =>
    finsum_add_mul_count f (mem_cycles.1 c.2).1.1 (mem_cycles.1 d.2).1.1 k)
  map_smul' r c := Subtype.ext (funext fun k => finsum_smul_mul_count f r (mem_cycles.1 c.2).1.1 k)

/-- The Lefschetz number, on the level of chains, of a map `f` of a finite graph to itself: the
number of vertices that `f` fixes, which is its trace on the chains of degree zero, minus its trace
on the chains of degree one.

See more: bar-natan-tangles-cobordisms p.45
Convention: the complex is the cellular chain complex of the graph, in the degrees one and zero; meant for finite graphs: an infinite number of fixed vertices counts as zero, and the trace is zero when there are infinitely many edges. -/
def lefschetzNumber (f : GraphMap Γ Γ) : R :=
  Nat.card {x // f.onVertex x = x} - LinearMap.trace R (chains R Γ) (chainMap R f)

end Published2.GraphHomology
