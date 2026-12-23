import Canon.Lemmas.Links2.ManifoldPush

/-!
# The canonical morphism from a family of manifolds to its push

## Main definition

* `Published2.ManifoldPush.pushHom X α`: the morphism from a finite family `X` of manifolds to its
  push along a map `α` of pointed finite sets.  It is the coCartesian lift of `α` with source `X`.
-/

universe u

open CategoryTheory FactorizationHomology

namespace Published2.ManifoldPush

/-- The canonical morphism from a finite family `(M_i)_{i < k}` of finitary manifolds to its push
`(N_j)_{j < l}` along a map `α` of pointed finite sets.  It lies over `α`, and for every `j` it is
the identity from the disjoint union of the `M_i` with `α i = j` to `N_j`.

See more: lurie-ha p.166
Convention: this is the universal morphism over `α` that starts at the family; a morphism of families is given by its map of indices and one map of the pointed disjoint unions. -/
def pushHom {n l : ℕ} (X : MfldOp.Fam.{u} n) (α : Fin X.1 → Option (Fin l)) : X ⟶ push X α :=
  ⟨(α, ⟨pushMap α, continuous_pushMap⟩), indexPt_pushMap, isEmbedding_pushMap⟩

end Published2.ManifoldPush
