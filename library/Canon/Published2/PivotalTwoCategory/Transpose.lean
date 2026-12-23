/-
Bending 1-morphisms with the folds of a pivotal 2-category.
-/
import Canon.Lemmas.Bicategory.Semistrict.Reverse

/-!
# Bends and transposes in a pivotal 2-category

In a pivotal 2-category with the unit object `I` every object `A` has a dual object `A#` and an
evaluation `A# ⊠ A ⟶ I`. Tensoring with an object and composing with its evaluation bends a
1-morphism around, to the right or to the left, and both together turn a 1-morphism `A ⟶ X` into a
1-morphism `X# ⟶ A#`.

## Main definitions

* `Published2.PivotalTwoCategory.evaluation V A`: the evaluation `A# ⊠ A ⟶ I`.
* `Published2.PivotalTwoCategory.bendRight V A X`, `Published2.PivotalTwoCategory.bendLeft V A X`:
  the bends, as functors on the categories of 1-morphisms.
* `Published2.PivotalTwoCategory.transpose V A X`: the equivalence between the categories of the
  1-morphisms `A ⟶ X` and `X# ⟶ A#`.
-/

noncomputable section

namespace Published2.PivotalTwoCategory

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P)

/-- The evaluation `A# ⊠ A ⟶ I` of an object `A` of a pivotal 2-category and its dual object: the
fold `e_{A#} : A# ⊠ A## ⟶ I` of the dual object, read along the equality `A## = A`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.50
Convention: the page writes the folds as `e_A : A ⊠ A# ⟶ I`; this is the fold of `A#`, whose dual object is `A`. -/
def evaluation (A : B) : M.tensorObj (V.dualObj A) A ⟶ M.tensorUnit :=
  V.evDual A

/-- Bending to the right: the functor from the 1-morphisms `A ⟶ X#` to the 1-morphisms `A ⊠ X ⟶ I`
that tensors with `X` on the right and composes with the evaluation of `X`, so that `f` is sent to
`(f ⊠ X) ≫ e` with `e : X# ⊠ X ⟶ I`.

See more: standard textbooks -/
def bendRight (A X : B) : (A ⟶ V.dualObj X) ⥤ (M.tensorObj A X ⟶ M.tensorUnit) :=
  M.tensorRight X ⋙ postcomp _ (evaluation V X)

/-- Bending to the left: the functor from the 1-morphisms `A ⟶ X` to the 1-morphisms `X# ⊠ A ⟶ I`
that tensors with `X#` on the left and composes with the evaluation of `X`, so that `f` is sent to
`(X# ⊠ f) ≫ e` with `e : X# ⊠ X ⟶ I`.

See more: standard textbooks -/
def bendLeft (A X : B) : (A ⟶ X) ⥤ (M.tensorObj (V.dualObj X) A ⟶ M.tensorUnit) :=
  M.tensorLeft (V.dualObj X) ⋙ postcomp _ (evaluation V X)

private theorem isEquivalence_bendRight (A X : B) : (bendRight V A X).IsEquivalence :=
  V.isEquivalence_bendDual A X

private theorem isEquivalence_bendLeft (A X : B) : (bendLeft V A X).IsEquivalence :=
  V.isEquivalence_bendLeft A X

/-- The transposition of 1-morphisms in a pivotal 2-category: the equivalence between the category
of 1-morphisms `A ⟶ X` and that of 1-morphisms `X# ⟶ A#` that composes the equivalence
`f ↦ (X# ⊠ f) ≫ e` to the 1-morphisms `X# ⊠ A ⟶ I` with the inverse of the equivalence
`h ↦ (h ⊠ A) ≫ e`. So the transpose `h` of `f` is characterised by an isomorphism between
`(h ⊠ A) ≫ e` and `(X# ⊠ f) ≫ e`.

See more: standard textbooks -/
def transpose (A X : B) : (A ⟶ X) ≌ (V.dualObj X ⟶ V.dualObj A) :=
  haveI := isEquivalence_bendLeft V A X
  haveI := isEquivalence_bendRight V (V.dualObj X) A
  (bendLeft V A X).asEquivalence.trans (bendRight V (V.dualObj X) A).asEquivalence.symm

end Published2.PivotalTwoCategory

end
