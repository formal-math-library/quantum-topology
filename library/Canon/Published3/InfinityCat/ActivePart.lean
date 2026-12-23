import Canon.Published2.OperadicNerve.Active
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# The active morphisms of an ∞-operad

An ∞-operad is an ∞-category with a map to the nerve of pointed finite sets. Its objects and the
morphisms over the active maps, which send only the base point to the base point, form a
subcategory.

## Main definition

* `Published3.activePart p`: the part of the active morphisms of an ∞-operad `p`.
-/

universe w

namespace Published3

open CategoryTheory Simplicial _root_.InfinityCat Published2.OperadicNerve

/-- The part of the **active morphisms** of an ∞-operad `O`, given by its map `p` to the nerve of
pointed finite sets: the simplices of `O` all of whose edges lie over active maps, the maps of
pointed sets that send only the base point to the base point.

See more: lurie-ha p.178
See more: lurie-ha p.212
Convention: stated for any simplicial set over the nerve of pointed finite sets. -/
def activePart {O : SSet.{w}} (p : O ⟶ NFin.{w}) : O.Subcomplex where
  obj d := {σ | ∀ (i j : Fin (d.unop.len + 1)) (h : i ≤ j), IsActive ((p.app d σ).map (homOfLE h))}
  map {d d'} f σ hσ := by
    change ∀ (i j : Fin (d'.unop.len + 1)) (h : i ≤ j),
      IsActive ((p.app d' (O.map f σ)).map (homOfLE h))
    rw [NatTrans.naturality_apply p f σ]
    exact fun i j h => hσ _ _ (f.unop.toOrderHom.monotone h)

end Published3
