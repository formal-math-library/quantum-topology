import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.Links2.InfinityPreoperad.Families

/-!
# The tensor product of algebras

The algebras of an ∞-operad in a symmetric monoidal infinity-category have a tensor product, taken
pointwise: they are the underlying infinity-category of a symmetric monoidal infinity-category.  We
give its total space over the nerve of pointed finite sets, for algebras of an ∞-preoperad.

## Main definitions

* `Published2.InfinityPreoperad.algebras X q`: the algebras of `X` in `q`, with their tensor
  product.
* `Published2.InfinityPreoperad.algebras.proj X q`: its map to the nerve of pointed finite sets.
* `Published2.InfinityPreoperad.algebras.evaluation X q`: the evaluation of algebras at the points
  of `X`.
* `Published2.InfinityPreoperad.algebras.restrict q f`: the restriction of algebras along a morphism
  `f` of ∞-preoperads.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial SSet
  InfinityCat

noncomputable section

namespace Published2.InfinityPreoperad

variable {C : SSet.{u}}

/-- The total space `Alg_X(C)^⊗` of the **algebras of the ∞-preoperad `X` in `q : C ⟶ N(Fin_*)`,
with their pointwise tensor product**.  A simplex over the simplex `s` of pointed finite sets is a
family of maps from `X` to `C` that lies over `x ↦ s ∧ x`, such that at every vertex of the family
the map sends marked edges of `X` to inert edges of `C`.  So a vertex over `⟨1⟩` is an algebra of
`X` in `C`, and one over `⟨m⟩` stands for `m` algebras.

See more: lurie-ha p.369
See more: lurie-ha p.370
See more: lurie-ha p.221
Convention: for an ∞-operad in place of X its inert edges are marked; the pairs of a point of ⟨m⟩ and a point of ⟨n⟩, the points of ⟨m⟩ ∧ ⟨n⟩, are in lexicographic order. -/
def algebras (X : InfinityPreoperad.{u}) (q : C ⟶ NFin.{u}) : (families X q).Subcomplex :=
  fullSubcomplex _ {v | ∀ e ∈ X.marked, IsInertEdgeOver q
    (((homVertexEquiv X.carrier C).symm ((pullback.fst _ _ : families X q ⟶ _).app _ v)).app _ e)}

/-- The map from `Alg_X(C)^⊗` to the nerve of pointed finite sets.

See more: lurie-ha p.369
See more: lurie-ha p.370 -/
def algebras.proj (X : InfinityPreoperad.{u}) (q : C ⟶ NFin.{u}) :
    (algebras X q : SSet.{u}) ⟶ NFin.{u} :=
  (algebras X q).ι ≫ pullback.snd _ _

/-- **Evaluation** of an algebra at a point of `X`, for all algebras and all points together.

See more: lurie-ha p.370 -/
def algebras.evaluation (X : InfinityPreoperad.{u}) (q : C ⟶ NFin.{u}) :
    (algebras X q : SSet.{u}) ⊗ X.carrier ⟶ C :=
  (β_ _ _).hom ≫ uncurry ((algebras X q).ι ≫ pullback.fst _ _)

/-- **Restriction of algebras** along a morphism `f : X ⟶ Y` of ∞-preoperads, as a map
`Alg_Y(C)^⊗ ⟶ Alg_X(C)^⊗`: composition with `f`.

See more: lurie-ha p.369 -/
def algebras.restrict {X Y : InfinityPreoperad.{u}} (q : C ⟶ NFin.{u}) (f : X ⟶ Y) :
    (algebras Y q : SSet.{u}) ⟶ (algebras X q : SSet.{u}) :=
  Subcomplex.lift ((algebras Y q).ι ≫ families.restrict q f)
    (range_le_fullSubcomplex _ fun v e he => by
      have h := (vertex_mem_fullSubcomplex_iff _).1 v.2 _ (f.map_mem e he)
      exact (congrArg (fun g : families Y q ⟶ _ => IsInertEdgeOver q
        (((homVertexEquiv X.carrier C).symm (g.app _ v.1)).app _ e))
        (families.restrict_fst q f)).mpr h)

end Published2.InfinityPreoperad
