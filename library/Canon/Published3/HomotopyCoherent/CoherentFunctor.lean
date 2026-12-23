/-
Homotopy coherent diagrams in a simplicial category.
-/
import Mathlib.AlgebraicTopology.SimplicialNerve

/-!
# Homotopy coherent diagrams

A homotopy coherent diagram of shape `P` in a simplicial category `C` is a simplicial functor to `C`
from the free simplicial resolution of the category `P`.  The resolution is glued from the
simplicial thickenings of the chains of arrows of `P`, so that a simplicial functor on it is a
family of simplicial functors on these thickenings.

## Main definitions

* `Published3.CoherentFunctor P C`: the homotopy coherent diagrams of shape `P` in `C`.
* `Published3.CoherentFunctor.restrict F G`: the restriction of `F` along a functor `G`.
-/

universe v u v' u' v'' u''

namespace Published3

open CategoryTheory MonoidalCategory SimplicialCategory

/-- The simplicial set of the **paths** from `i` to `j` in a linear order `J`, the mapping space of
the simplicial thickening of `J`: the nerve of the set, ordered by inclusion, of the sets of
elements of `J` between `i` and `j` that contain `i` and `j`. -/
abbrev thickeningPaths {J : Type v} [LinearOrder J] (i j : J) : SSet.{v} :=
  sHom (SimplicialThickening.mk i) (SimplicialThickening.mk j)

/-- The image of the paths from `i` to `j` under a monotone map. -/
abbrev thickeningPaths.map {J K : Type v} [LinearOrder J] [LinearOrder K] (θ : J →o K) (i j : J) :
    thickeningPaths i j ⟶ thickeningPaths (θ i) (θ j) :=
  (SimplicialThickening.functor θ).map (.mk i) (.mk j)

/-- A **homotopy coherent diagram** of shape `P` in the simplicial category `C`: an object `F p` for
every object `p` of `P` and, for every chain `p₀ ⟶ ⋯ ⟶ pₙ` of arrows of `P` and any two of its
vertices, a map from the simplicial set of the paths from `i` to `j` in `{0, …, n}` to the mapping
space from `F pᵢ` to `F pⱼ`.  So an arrow `p ⟶ q` gives a map `F p ⟶ F q`, two composable arrows a
homotopy from the map of their composite to the composite of their maps, and longer chains give
higher homotopies.  The maps of a chain form a simplicial functor, and they are compatible with the
monotone maps that repeat or leave out vertices of a chain.

Original citation: Riehl (2014), Categorical homotopy theory, p.241.
See more: Riehl, Homotopy coherent structures, arXiv:1801.07404, Definitions I.2.6 and I.3.1; Riehl,
Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, 5.1
Original citation: Riehl (2014), Categorical homotopy theory, p.246.
See more: Riehl, Homotopy coherent structures, arXiv:1801.07404, Theorem II.2.4, Corollary II.2.6(i);
Riehl, Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834; Riehl, Homotopical categories, arXiv:1904.00886
Convention: the simplicial functor on the resolution `FU•P` of `P`, which is glued from the simplicial thickenings of the chains of `P`, is given by its restrictions to these. -/
structure CoherentFunctor (P : Type u') [Category.{v'} P] (C : Type u) [Category.{v} C]
    [SimplicialCategory C] where
  /-- The object of `C` at an object of `P`. -/
  obj : P → C
  /-- The maps and homotopies of a chain of arrows of `P`. -/
  map {n : ℕ} (σ : ComposableArrows P n) (i j : ULift.{v} (Fin (n + 1))) :
    thickeningPaths i j ⟶ sHom (obj (σ.obj i.down)) (obj (σ.obj j.down))
  /-- The path with one element goes to the identity. -/
  map_id {n : ℕ} (σ : ComposableArrows P n) (i : ULift.{v} (Fin (n + 1))) :
    eId SSet (SimplicialThickening.mk i) ≫ map σ i i = eId SSet (obj (σ.obj i.down))
  /-- The union of two paths goes to the composite. -/
  map_comp {n : ℕ} (σ : ComposableArrows P n) (i j k : ULift.{v} (Fin (n + 1))) :
    sHomComp (SimplicialThickening.mk i) (.mk j) (.mk k) ≫ map σ i k =
      (map σ i j ⊗ₘ map σ j k) ≫
        sHomComp (obj (σ.obj i.down)) (obj (σ.obj j.down)) (obj (σ.obj k.down))
  /-- The maps of a chain restrict to those of the chains on some of its vertices. -/
  map_reindex {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (σ : ComposableArrows P n)
    (i j : ULift.{v} (Fin (m + 1))) :
    map (θ.monotone.functor ⋙ σ) i j =
      thickeningPaths.map θ.uliftMap i j ≫ map σ (θ.uliftMap i) (θ.uliftMap j)

/-- The **restriction** of a homotopy coherent diagram `F` of shape `P` along a functor `G : Q ⥤ P`:
a chain of arrows of `Q` has the maps and homotopies of its image under `G`.

Original citation: Riehl (2014), Categorical homotopy theory, p.247.
See more: Riehl, Homotopical categories, arXiv:1904.00886 -/
def CoherentFunctor.restrict {P : Type u'} [Category.{v'} P] {Q : Type u''} [Category.{v''} Q]
    {C : Type u} [Category.{v} C] [SimplicialCategory C] (F : CoherentFunctor P C) (G : Q ⥤ P) :
    CoherentFunctor Q C where
  obj q := F.obj (G.obj q)
  map σ := F.map (σ ⋙ G)
  map_id σ := F.map_id (σ ⋙ G)
  map_comp σ := F.map_comp (σ ⋙ G)
  map_reindex θ σ := F.map_reindex θ (σ ⋙ G)

end Published3
