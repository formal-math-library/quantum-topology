/-
Trivalent-ambidextrous pairs.
-/
import Canon.ModifiedTrace
import Canon.TensorCat.PartialTrace
import Canon.Lemmas.TensorCat.Ambidexterity.PartialTrace

/-!
# Trivalent-ambidextrous pairs

A trivalent graph on the sphere whose edges are coloured by simple objects of a pivotal category is
cut open at an edge of colour `V`, which leaves a multiple of the identity of `V`. A function `d` on
a class of simple objects is trivalent-ambidextrous when `d V` times this number is the same for all
the edges of a connected graph. As two edges that meet at a vertex can be cut together, which leaves
a vertex and one morphism, it is enough to ask this for the graphs with two vertices.

## Main definitions

* `FurtherTheory.IsTrivalentAmbidextrous k A d`: the pair `(A, d)` is trivalent-ambidextrous.
-/

namespace FurtherTheory

open CategoryTheory MonoidalCategory

universe w v u

/-- A class `A` of objects of a pivotal `k`-linear category and a function `d` form a
*trivalent-ambidextrous pair* when `A` consists of simple objects and is closed under duals, `d` is
invariant under duality and isomorphism on `A`, and a trivalent graph on the sphere with colours in
`A` that is cut open at one of its edges gives the same number `d V * ⟨T⟩` for all its edges. The
last law is asked for the graphs with the two vertices `f` and `g` and three edges of colours `V`,
`W` and `S`. By `FurtherTheory.isTrivalentAmbidextrous_iff` it gives the law for every trivalent
graph with colours in `A`.

See more: geer-patureau-virelizier-traces-ideals p.16
See more: gpt-modified-6j-symbols p.7
Convention: the law for graphs with two vertices gives it for every connected trivalent graph: two edges that meet at a vertex, cut together, leave the vertex and one morphism from its third edge. -/
structure IsTrivalentAmbidextrous (k : Type w) [CommRing k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] (A : ObjectProperty C) (d : C → k) : Prop where
  /-- The objects of the class are simple. -/
  isSimple : ∀ V : C, A V → ModifiedTrace.IsSimple k V
  /-- The class is closed under duals. -/
  rightDual_mem : ∀ V : C, A V → A (Vᘁ : C)
  /-- The function is invariant under duality. -/
  apply_rightDual : ∀ V : C, A V → d (Vᘁ : C) = d V
  /-- The function is invariant under isomorphism. -/
  apply_eq_of_iso : ∀ V W : C, A V → A W → (V ≅ W) → d V = d W
  /-- The graph with the vertices `f` and `g` gives the same number at each of its three edges. -/
  cut_eq_cut : ∀ V W S : C, A V → A W → A S → ∀ (f : V ⊗ W ⟶ S) (g : S ⟶ V ⊗ W) (a b c : k),
    TensorCat.partialTracePlus PivotalCategoryB.pivotalNatIso (f ≫ g) = a • 𝟙 V →
      TensorCat.partialTraceMinus PivotalCategoryB.pivotalNatIso (f ≫ g) = b • 𝟙 W →
        g ≫ f = c • 𝟙 S → d V * a = d S * c ∧ d W * b = d S * c

end FurtherTheory
