import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Algebra
import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Canon.CategoryTheory.Presentable.DGCategory.TensorProduct

/-!
# Discs in the punctured surface of a gluing pattern

The factorization homology of the punctured surface of a gluing pattern `P`, with coefficients in a
braided tensor category `C`, is the category of modules over the algebra `a_P`.  An embedding of `m`
discs gives a functor to it from the `m`-tuples of objects of `C`, the labels of the discs.  This
functor is identified with a free module functor.

## Main definition

* `Published2.PatternDiscs.functor P A m`: the free module functor
  `(V₁, …, Vₘ) ↦ a_P ⊗ V₁ ⊗ ⋯ ⊗ Vₘ`.
-/

open CategoryTheory MonoidalCategory

namespace Published2.PatternDiscs

variable {n : ℕ} {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The free module functor `(V₁, …, Vₘ) ↦ a_P ⊗ V₁ ⊗ ⋯ ⊗ Vₘ` from the `m`-tuples of objects of `C`
to the modules over the algebra `a_P` of the gluing pattern `P`.  It is the functor with which the
source identifies the one that `m` discs in the punctured surface, labelled `V₁, …, Vₘ`, induce on
factorization homology.

See more: bzbj-integrating-quantum-groups p.41 -/
noncomputable def functor (P : Surface.GluingPattern n) (A : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (m : ℕ) :
    (Fin m → C) ⥤ Mod C (GluingPattern.algebra P A).X :=
  tensorTupleFunctor C m ⋙ Mod.free (GluingPattern.algebra P A).X

end Published2.PatternDiscs
