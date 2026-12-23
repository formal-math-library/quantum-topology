import Canon.FactorizationHomology.MfldOperad
import Canon.Lemmas.Links2.FinitaryUnion

/-!
# Push of a finite family of manifolds along a map of pointed finite sets

The finite families of finitary manifolds of dimension `n` are the objects of the category of
operators `FactorizationHomology.MfldOp.Fam n` of the manifolds with disjoint union.  A map of
pointed finite sets from `⟨k⟩` to `⟨l⟩` pushes a family with `k` members forward to one with `l`
members, by disjoint unions.

## Main definition

* `Published2.ManifoldPush.push X α`: the push of the family `X` along `α`.  The canonical morphism
  from `X` to it is `Published2.ManifoldPush.pushHom`.
-/

universe u

open FactorizationHomology

namespace Published2.ManifoldPush

/-- The push of a finite family `(M_i)_{i < k}` of finitary manifolds of dimension `n` along a map
`α` of pointed finite sets from `⟨k⟩` to `⟨l⟩`: the family `(N_j)_{j < l}` in which `N_j` is the
disjoint union of the `M_i` with `α i = j`.  The `M_i` with index `i` sent to the base point are
left out, and `N_j` is empty if `α` does not take the value `j`.

See more: lurie-ha p.166 ; lurie-ha p.165
Convention: a map of pointed sets from `⟨k⟩` to `⟨l⟩` is a function `Fin k → Option (Fin l)`, whose value `none` is the base point. -/
def push {n l : ℕ} (X : MfldOp.Fam.{u} n) (α : Fin X.1 → Option (Fin l)) : MfldOp.Fam.{u} n :=
  ⟨l, fun j =>
    ⟨TopCat.of (Σ i : {i // α i = some j}, X.2 i), FinitaryUnion.sigma fun i => (X.2 i).2⟩⟩

end Published2.ManifoldPush
