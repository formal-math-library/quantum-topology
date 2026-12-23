/-
The endofunctor of families of objects that a graph determines.
-/
import Canon.Lemmas.CategoryTheory.LinearEndofunctors
import Mathlib.Combinatorics.Graph.Basic

/-!
# The endofunctor of a graph

Let `G` be a graph, possibly with loops and multiple edges, with finitely many edges at every
vertex. The graph acts on the families `x` of objects of a category with finite direct sums, indexed
by the vertices: the new object at the vertex `i` is the direct sum of the objects `x j` over all
edges from `i` to vertices `j`. For vector spaces this is an endofunctor of the semisimple category
with simple objects indexed by the vertices, and its matrix is the adjacency matrix of the graph.

## Main definitions

* `Published2.GraphModule.graphFunctor G`: the endofunctor of the graph `G`.
* `Published2.GraphModule.graphEndo G k C`: the same as an object of the monoidal category of
  `k`-linear endofunctors.
-/

noncomputable section

namespace Published2.GraphModule

open CategoryTheory Limits
open scoped Graph

universe w v u

/-- The edges of a graph between the vertices `i` and `j`; for `i = j` these are the loops at `i`.
Their number is the entry at `i` and `j` of the adjacency matrix. -/
abbrev Edges {I E : Type*} (G : Graph I E) (i j : V(G)) : Type _ :=
  {e : E // G.IsLink e i j}

variable {I E : Type*} (G : Graph I E) [∀ i, Finite (Σ j, Edges G i j)]
  (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C]

variable {C} in
/-- The **endofunctor of a graph** `G` on the families of objects of `C` indexed by the vertices:
the family `x` goes to the family whose object at the vertex `i` is the direct sum `⨁ x j` over all
vertices `j` and all edges between `i` and `j`, and morphisms of families go to their direct sums.

See more: standard notion (P. Etingof and V. Ostrik, Module categories over representations of SL_q(2) and graphs)
Convention: the families are functors on the discrete category of vertices, with values in any additive category, for example vector spaces; the graph may be infinite, with finitely many edges at each vertex; a loop at `i` is one edge between `i` and `i`, as in the adjacency matrix of a tadpole. -/
def graphFunctor : (Discrete V(G) ⥤ C) ⥤ (Discrete V(G) ⥤ C) where
  obj x := Discrete.functor fun i => ⨁ fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩
  map f := Discrete.natTrans fun i => biproduct.map fun s => f.app ⟨s.1⟩

variable {C} in
private theorem biproductMap_add {J : Type*} [Finite J] {x y : J → C} (f g : ∀ j, x j ⟶ y j) :
    biproduct.map (fun j => f j + g j) = biproduct.map f + biproduct.map g := by
  ext
  simp

instance : (graphFunctor G (C := C)).Additive where
  map_add {x y f g} := NatTrans.ext <| funext fun i => by
    rw [NatTrans.app_add]
    dsimp [graphFunctor]
    exact biproductMap_add _ _

variable {C k} in
private theorem biproductMap_smul {J : Type*} [Finite J] {x y : J → C} (r : k)
    (f : ∀ j, x j ⟶ y j) : biproduct.map (fun j => r • f j) = r • biproduct.map f := by
  ext
  simp

instance : (graphFunctor G (C := C)).Linear k where
  map_smul {x y} f r := NatTrans.ext <| funext fun i => by
    rw [NatTrans.app_smul]
    dsimp [graphFunctor]
    exact biproductMap_smul _ _

/-- The endofunctor of a graph as an object of the monoidal category of `k`-linear endofunctors of
the category of families, in which the tensor product is the composition. A module category over the
Temperley–Lieb category, or over the representations of quantum `SL(2)`, is given by such an object
together with a cup and a cap that satisfy the triangle identities and give the circle its value.

See more: standard notion (P. Etingof and V. Ostrik, Module categories over representations of SL_q(2) and graphs) -/
def graphEndo : LinearEndofunctor k (Discrete V(G) ⥤ C) :=
  ⟨graphFunctor G, inferInstance, inferInstance⟩

end Published2.GraphModule

end
