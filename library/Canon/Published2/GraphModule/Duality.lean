/-
The endofunctor of a graph with non-degenerate forms on its edges is dual to itself.
-/
import Canon.Lemmas.Links2.GraphModule
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Self-duality of the endofunctor of a graph

If the bilinear forms on the edges of a graph are non-degenerate, the cap that belongs to them and
the cup with the inverse matrices satisfy the triangle identities. They then make the endofunctor of
the graph its own dual in the monoidal category of linear endofunctors.

## Main definitions

* `Published2.GraphModule.selfDual`: the duality.
-/

noncomputable section

namespace Published2.GraphModule

open CategoryTheory Limits MonoidalCategory
open scoped Graph

universe w v u

attribute [local instance] endofunctorMonoidalCategory

variable {I E : Type*} {G : Graph I E} [∀ i, Finite (Σ j, Edges G i j)]
  [∀ i j, Fintype (Edges G i j)] [∀ i j, DecidableEq (Edges G i j)]
  {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C]

/-- The **self-duality of the endofunctor of a graph**. If the matrices `a` of the cup and `b` of
the cap satisfy `a i j * b j i = 1` for all vertices `i`, `j`, the cup and the cap are the
coevaluation and the evaluation by which the endofunctor of the graph is its own dual in the
category of linear endofunctors. For `b = -a` the condition is `a i j * a j i = -1`.

See more: standard notion (P. Etingof and V. Ostrik, Module categories over representations of SL_q(2) and graphs)
Convention: cup and cap have independent matrices; every family of invertible matrices `b` of the cap, which are those of non-degenerate forms, has exactly one matching family for the cup. -/
@[instance_reducible]
def selfDual {a b : ∀ i j, Matrix (Edges G i j) (Edges G j i) k} (h : ∀ i j, a i j * b j i = 1) :
    ExactPairing (graphEndo G k C) (graphEndo G k C) where
  coevaluation' := ObjectProperty.homMk (cup G a)
  evaluation' := ObjectProperty.homMk (cap G b)
  coevaluation_evaluation' := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => ?_))
    change (cup G a).app ((graphFunctor G).obj x) ≫ 𝟙 _ ≫ (graphFunctor G).map ((cap G b).app x) =
      𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, cup_app_comp_map_cap h]
  evaluation_coevaluation' := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x => ?_))
    change (graphFunctor G).map ((cup G a).app x) ≫ 𝟙 _ ≫ (cap G b).app ((graphFunctor G).obj x) =
      𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.id_comp, map_cup_comp_cap_app h]

end Published2.GraphModule

end
