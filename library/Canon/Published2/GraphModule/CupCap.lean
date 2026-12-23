/-
Cup and cap of the endofunctor of a graph with bilinear forms on its edges.
-/
import Canon.Published2.GraphModule.Functor
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Cup and cap of a graph with bilinear forms on its edges

The square of the endofunctor of a graph sends a family `x` to the family with the direct sum of the
objects `x l` over the walks of two edges that start at the vertex `i` and end at a vertex `l`. The
walks from `i` to a vertex `j` and back give maps from `x i` to this sum and from this sum to `x i`.
A scalar for each of these walks makes of them a cup and a cap, natural in `x`. The scalars for `i`
and `j` are the matrix of a bilinear form on the space spanned by the edges from `i` to `j` and the
space spanned by the edges from `j` to `i`.

## Main definitions

* `Published2.GraphModule.cup G a`: the cup with the matrices `a`.
* `Published2.GraphModule.cap G b`: the cap with the matrices `b`.
-/

noncomputable section

namespace Published2.GraphModule

open CategoryTheory Limits
open scoped Graph

universe w v u

variable {I E : Type*} (G : Graph I E) [∀ i, Finite (Σ j, Edges G i j)]
  {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C]

private theorem finite_edges (i j : V(G)) : Finite (Edges G i j) :=
  Finite.of_injective (Sigma.mk j) sigma_mk_injective

/-- The **cup** (coevaluation) of a graph with a matrix `a i j` for each two vertices, whose rows
are the edges from `i` to `j` and whose columns are the edges from `j` to `i`. It is the natural
transformation from the identity to the square of the endofunctor of the graph which at the vertex
`i` sends `x i` by the scalar `a i j e f` to the summand `x i` of the walk from `i` along `e` to `j`
and along `f` back to `i`, and to the summands of the other walks by zero.

See more: standard notion (P. Etingof and V. Ostrik, Module categories over representations of SL_q(2) and graphs)
Convention: the weight of the cup at the vertex `i` on the walk from `i` along `e` to `j` and along `f` back to `i` is `a i j e f`. -/
def cup (a : ∀ i j, Matrix (Edges G i j) (Edges G j i) k) :
    𝟭 (Discrete V(G) ⥤ C) ⟶ graphFunctor G ⋙ graphFunctor G where
  app x := Discrete.natTrans fun i => biproduct.lift
    (f := fun s : Σ j, Edges G i.as j => ⨁ fun t : Σ l, Edges G s.1 l => x.obj ⟨t.1⟩) fun s =>
      ∑ᶠ f, a i.as s.1 s.2 f •
        biproduct.ι (fun t : Σ l, Edges G s.1 l => x.obj ⟨t.1⟩) ⟨i.as, f⟩
  naturality x y f := by
    ext ⟨i⟩
    refine biproduct.hom_ext _ _ fun s => ?_
    have := finite_edges G s.1 i
    have := Fintype.ofFinite (Edges G s.1 i)
    simp [graphFunctor, finsum_eq_sum_of_fintype, Preadditive.comp_sum, Preadditive.sum_comp]

/-- The **cap** (evaluation) of a graph with a matrix `b i j` for each two vertices, whose rows are
the edges from `i` to `j` and whose columns are the edges from `j` to `i`. It is the natural
transformation from the square of the endofunctor of the graph to the identity which at the vertex
`i` sends the summand `x i` of the walk from `i` along `e` to `j` and along `f` back to `i` to `x i`
by the scalar `b i j e f`, and the summands of the other walks to zero. So `b i j` is the matrix of
the bilinear form that pairs the edges from `i` to `j` with the edges from `j` to `i`.

See more: standard notion (P. Etingof and V. Ostrik, Module categories over representations of SL_q(2) and graphs)
Convention: the weight of the cap at the vertex `i` on the walk from `i` along `e` to `j` and along `f` back to `i` is `b i j e f`. -/
def cap (b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k) :
    graphFunctor G ⋙ graphFunctor G ⟶ 𝟭 (Discrete V(G) ⥤ C) where
  app x := Discrete.natTrans fun i => biproduct.desc
    (f := fun s : Σ j, Edges G i.as j => ⨁ fun t : Σ l, Edges G s.1 l => x.obj ⟨t.1⟩) fun s =>
      ∑ᶠ f, b i.as s.1 s.2 f •
        biproduct.π (fun t : Σ l, Edges G s.1 l => x.obj ⟨t.1⟩) ⟨i.as, f⟩
  naturality x y f := by
    ext ⟨i⟩
    let F (z : Discrete V(G) ⥤ C) (s : Σ j, Edges G i j) : C :=
      ⨁ fun t : Σ l, Edges G s.1 l => z.obj ⟨t.1⟩
    refine biproduct.hom_ext' (f := F x) _ _ fun s => ?_
    change biproduct.ι (F x) s ≫ biproduct.map (g := F y)
        (fun s => biproduct.map fun t => f.app ⟨t.1⟩) ≫ biproduct.desc (f := F y) _ =
      biproduct.ι (F x) s ≫ biproduct.desc (f := F x) _ ≫ f.app ⟨i⟩
    have := finite_edges G s.1 i
    have := Fintype.ofFinite (Edges G s.1 i)
    rw [biproduct.ι_map_assoc, biproduct.ι_desc, biproduct.ι_desc_assoc]
    simp [finsum_eq_sum_of_fintype, Preadditive.comp_sum, Preadditive.sum_comp]

end Published2.GraphModule

end
