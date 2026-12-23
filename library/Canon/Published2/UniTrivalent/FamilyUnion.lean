/-
The disjoint union of a finite family of uni-trivalent graphs.
-/
import Canon.Jacobi.Sum
import Canon.Lemmas.Links2.UniTrivalent.HalfEdges
import Mathlib.Data.Finite.Sigma

/-!
# Disjoint unions of families of uni-trivalent graphs

## Main definitions

* `Published2.UniTrivalent.familyUnion D`: the graph that consists of all graphs of the family `D`.
-/

namespace Published2.UniTrivalent

open Jacobi

/-- The **disjoint union of a finite family** of uni-trivalent graphs.  Its trivalent vertices, with
their cyclic orders, its legs and its edges are those of all the graphs of the family.

See more: standard textbooks
Convention: of graphs with named vertices and legs; the vertices and legs of the graph number `i` are named by pairs with first entry `i`. -/
def familyUnion {ι : Type*} [Finite ι] {V L : ι → Type*} (D : ∀ i, Diagram (V i) (L i)) :
    Diagram (Σ i, V i) (Σ i, L i) :=
  haveI := fun i => (D i).finite_vertices
  haveI := fun i => (D i).finite_legs
  .ofPerm (halfEdgeEquiv V L) (Equiv.sigmaCongrRight fun i => (D i).pair)
    (fun x => Sigma.ext rfl (heq_of_eq ((D x.1).pair_pair x.2)))
    (fun x h => (D x.1).pair_ne x.2 (eq_of_heq (Sigma.mk.inj h).2))

end Published2.UniTrivalent
