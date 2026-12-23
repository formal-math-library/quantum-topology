/-
Symmetric monoidal categories as symmetric monoidal infinity-categories.
-/
import Canon.Lemmas.Links3.HigherCategory.CategoryNerve
import Canon.Lemmas.Links3.HigherCategory.GammaCategory
import Canon.Lemmas.Links3.HigherCategory.SegalQuasicategory
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

/-!
# Symmetric monoidal categories as symmetric monoidal infinity-categories

The value of the Γ-category of a small symmetric monoidal category `C` at a set with `m` elements
besides the base point is the `m`-th power of `C`, up to equivalence.  So the nerves of the values
form a symmetric monoidal infinity-category, whose underlying infinity-category is the nerve of `C`.

## Main definitions

* `Published3.MonoidalHigherCategory.ofCategory C`: the symmetric monoidal infinity-category of a
  small symmetric monoidal category `C`.
* `Published3.MonoidalHigherCategory.coCartesian C`: the one of a small category `C` with finite
  coproducts.
-/

universe u

open CategoryTheory Limits HigherCat

namespace Published3

/-- The pointed sets `⟨m⟩ = {0, …, m}` of Segal's category among all finite pointed sets. -/
def pointedSet : SegalGamma ⥤ FinitePointed :=
  ObjectProperty.lift _ (inducedFunctor _) fun m => inferInstanceAs (Finite (Fin (Nat.succ m)))

variable (C : Type u) [SmallCategory C]

/-- The Segal maps of the Γ-category of a symmetric monoidal category are equivalences. -/
theorem isEquivalence_segal_gammaCategory [MonoidalCategory C] [SymmetricCategory C] (m : ℕ) :
    (Functor.pi' fun β : Fin m => ((pointedSet ⋙ gammaCategory C).map
      (SegalGamma.segalMorphism m β)).toFunctor).IsEquivalence := by
  have h : ∀ x : Fin 2, x ≠ 0 → x = 1 := by decide
  refine SumDiagrams.isEquivalence_pi'_map C (A := pointedSet.obj m) (B := pointedSet.obj (1 : ℕ))
    (finSuccAboveEquiv 0) (one_ne_zero (α := Fin 2)) h _ fun β (x : Fin (m + 1)) => ?_
  change (if x.val = β.succ.val then (1 : Fin 2) else 0) = 1 ↔ x = β.succ
  simp [Fin.ext_iff]

namespace MonoidalHigherCategory

/-- A small **symmetric monoidal category** `C` **as a symmetric monoidal ∞-category**: its value at
the pointed set `⟨m⟩` is the nerve of the category of sum diagrams in `C` over `⟨m⟩`.  The
underlying ∞-category is equivalent to the nerve of `C`.

See more: lurie-ha p.183
Convention: a symmetric monoidal ∞-category is a functor from finite pointed sets to quasicategories with the Segal condition, where the source has a coCartesian fibration over the finite pointed sets. -/
noncomputable def ofCategory [MonoidalCategory C] [SymmetricCategory C] :
    MonoidalHigherCategory.{u} 0 where
  diagram := (pointedSet ⋙ gammaCategory C ⋙ nerveFunctor) ⋙ Functor.const _
  quasicategory m _ :=
    inferInstanceAs (SSet.Quasicategory (nerve (SumDiagram C (pointedSet.obj m))))
  isSymmetricMonoidalComplete := isSymmetricMonoidalComplete_of_segal _
    (fun m => isCompleteNFoldSegal_classifyingSegalSpace_nerve (SumDiagram C (pointedSet.obj m)))
    fun m => isEquivalence_lift_nerveMap _ (isEquivalence_segal_gammaCategory C m)

/-- The **coCartesian symmetric monoidal structure** on a small category `C` with finite coproducts,
as a symmetric monoidal ∞-category: the tensor product of two objects is their coproduct, and the
unit is the initial object.

See more: lurie-ha p.281 -/
noncomputable def coCartesian [HasFiniteCoproducts C] : MonoidalHigherCategory.{u} 0 :=
  @ofCategory C _ (monoidalOfHasFiniteCoproducts C) (symmetricOfHasFiniteCoproducts C)

end MonoidalHigherCategory

end Published3
