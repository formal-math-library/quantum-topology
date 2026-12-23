import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Published2.SingularExcision.Chains

/-!
# Chain maps in the proof of excision

A map of pairs induces a chain map of relative singular chains. For two subspaces `A` and `B` of a
space `X` the relative chains of `(B, A ∩ B)` do not change when the chains of `A` are added and
divided out again. By subdivision the sums of chains of `A` and of `B` compute the homology of `X`
if the interiors of `A` and `B` cover `X`; this is excision.

## Main definitions

* `Published2.SingularExcision.relativeChainMap R f`: the map `S_*(X, A; R) → S_*(Y, B; R)` of a map
  `f` of pairs.
* `Published2.SingularExcision.quotientMap M A B`: the map
  `S_*(B) / S_*(A ∩ B) → (S_*(A) + S_*(B)) / S_*(A)`.
-/

universe v u w

open CategoryTheory Limits AlgebraicTopology

noncomputable section

namespace Published2.SingularExcision

/-- The **chain map of a map of pairs** `f : (X, A) → (Y, B)`: the map `S_*(X, A; R) → S_*(Y, B; R)`
of relative singular chain complexes that sends the class of a chain of `X` to the class of its
image under `f`.

See more: standard textbooks -/
def relativeChainMap (R : Type u) [CommRing R] {P Q : TopPair.{u}} (f : P ⟶ Q) :
    TopPair.singularChainComplex R P ⟶ TopPair.singularChainComplex R Q :=
  cokernel.map _ _ ((TopCat.singularChainComplex R).map (TopPair.Hom.snd f))
    ((TopCat.singularChainComplex R).map (TopPair.Hom.fst f)) (by
      rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w])

variable {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (M : C)
  {X : TopCat.{u}}

/-- A larger subspace has more chains. -/
theorem chains_mono {A B : Set X} (h : A ⊆ B) : chains M A ≤ chains M B :=
  le_of_eq_of_le (congrArg (fun φ ↦ imageSubobject φ)
      (((singularChainComplexFunctor C).obj M).map_comp
        (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩ : TopCat.of A ⟶ TopCat.of B)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of B ⟶ X)))
    (imageSubobject_comp_le _ _)

/-- For subspaces `A` and `B` of a space, the **map of quotient complexes**
`S_*(B) / S_*(A ∩ B) → (S_*(A) + S_*(B)) / S_*(A)` that the inclusions of `S_*(B)` and of
`S_*(A ∩ B)` induce.

See more: standard textbooks
Convention: the coefficients are an object of an abelian category with coproducts, for instance a module over a ring. -/
def quotientMap (A B : Set X) :
    cokernel ((chains M (A ∩ B)).ofLE (chains M B) (chains_mono M Set.inter_subset_right)) ⟶
      cokernel ((chains M A).ofLE (chains M A ⊔ chains M B) le_sup_left) :=
  cokernel.map _ _ ((chains M (A ∩ B)).ofLE (chains M A) (chains_mono M Set.inter_subset_left))
    ((chains M B).ofLE (chains M A ⊔ chains M B) le_sup_right) (by
      rw [Subobject.ofLE_comp_ofLE, Subobject.ofLE_comp_ofLE])

end Published2.SingularExcision
