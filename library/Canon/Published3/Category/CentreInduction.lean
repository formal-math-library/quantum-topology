/-
Induction from a semisimple pivotal category to its Drinfeld centre.
-/
import Canon.Lemmas.Center.Induction
import Canon.Lemmas.Links3.Category.SplittingDual
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.TensorCat.DrinfeldCenter

/-!
# Induction to the Drinfeld centre

Let `C` be a semisimple pivotal category with finitely many simple objects `S i`.  The functor that
forgets the half-braidings of the Drinfeld centre of `C` has a left adjoint.  Its value at an object
`V` is the direct sum of the objects `S i ⊗ V ⊗ (S i)*` with a canonical half-braiding.

## Main definition

* `Published3.DrinfeldCenter.induction hS`: this functor from `C` to the Drinfeld centre.
-/

noncomputable section

namespace Published3.DrinfeldCenter

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat.DrinfeldCenter

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [HasFiniteBiproducts C] {ι : Type*} [Fintype ι] {S : ι → C}

/-- **Induction** from a semisimple pivotal category `C`, with the finitely many simple objects
`S i`, to the Drinfeld centre of `C`: the left adjoint of the functor that forgets half-braidings.
The object `V` goes to `⨁ i, S i ⊗ V ⊗ (S i)*`.  The half-braiding of this object with `W` is, from
the summand `i` to the summand `j`, a sum of morphisms `φ ⊗ V ⊗ φ'`, where
`φ' : (S i)* ⊗ W ⟶ (S j)*` runs through a basis and `φ : S i ⟶ W ⊗ S j` through the transposes of
the dual basis.

Convention: the dual basis is that for the composition of morphisms, which replaces the factors `√dᵢ √dⱼ` of the source by `dⱼ`; the source notes that this gives an equivalent definition.

See more: kirillov-balsam-turaev-viro-extended-tqft p.7 -/
def induction (hS : IsSplittingFamily k S) : C ⥤ TensorCat.DrinfeldCenter C :=
  letI := PivotalCategoryB.rigidCategory C
  letI := fun i => PivotalCategoryB.leftDualPairing (S i)
  have h : CenterInduction.IsSplitSemisimple k fun i => (S i)ᘁ :=
    isSplitSemisimple_dual (isSplitSemisimple_of_isSplittingFamily hS)
  Adjunction.leftAdjointOfEquiv (G := forget C)
    (F_obj := fun V => CenterInduction.induction S V h)
    (fun _ Y => CenterInduction.inductionHomEquiv S h Y)
    (fun _ _ _ g Ψ => CenterInduction.inductionHomEquiv_comp S h Ψ g)

end Published3.DrinfeldCenter

end
