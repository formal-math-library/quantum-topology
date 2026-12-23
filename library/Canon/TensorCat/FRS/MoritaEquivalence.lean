import Canon.TensorCat.FRS.InductionBimodule
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Morita equivalence of algebras by bimodules

* `CategoryTheory.BimoduleStructure.IsTensorOver`: a bimodule is the tensor product of two
  bimodules over the algebra between them.
* `TensorCat.IsBimoduleMoritaEquivalent`: two algebras are Morita equivalent by bimodules.
-/

universe v u

namespace CategoryTheory

open MonoidalCategory Limits

/-- A map `π : M ⊗ N ⟶ X` exhibits the `(A, A')`-bimodule `X` as the tensor product `M ⊗_B N` of
an `(A, B)`-bimodule `M` and a `(B, A')`-bimodule `N`: it coequalises the right action on `M` and
the left action on `N`, is universal with this property, and commutes with the outer actions.

See more: egno-tensor-categories p.162 ; egno-tensor-categories p.163
Convention: the tensor product is given by its universal property, as a predicate on a cocone with outer actions, in any monoidal category; where `⊗` preserves coequalisers the compatible actions exist and are unique. -/
structure BimoduleStructure.IsTensorOver {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A B A' M N X : C} [MonObj A] [MonObj B] [MonObj A'] (P : BimoduleStructure A B M)
    (Q : BimoduleStructure B A' N) (R : BimoduleStructure A A' X) (π : M ⊗ N ⟶ X) : Prop where
  /-- `π` coequalises the two inner actions. -/
  condition : P.actRight ▷ N ≫ π = ((α_ M B N).hom ≫ M ◁ Q.actLeft) ≫ π
  /-- `π` is a coequaliser of the two inner actions. -/
  isCoequalizer : Nonempty (IsColimit (Cofork.ofπ π condition))
  /-- `π` commutes with the left actions. -/
  left_compat : A ◁ π ≫ R.actLeft = (α_ A M N).inv ≫ P.actLeft ▷ N ≫ π
  /-- `π` commutes with the right actions. -/
  right_compat : π ▷ A' ≫ R.actRight = (α_ M N A').hom ≫ M ◁ Q.actRight ≫ π

end CategoryTheory

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- Two algebras `A`, `B` of a monoidal category are Morita equivalent by bimodules when there
are an `(A, B)`-bimodule `M` and a `(B, A)`-bimodule `N` with `M ⊗_B N ≅ A` as `(A, A)`-bimodules
and `N ⊗_A M ≅ B` as `(B, B)`-bimodules.

See more: kong-anyon-condensation-tensor p.44
Convention: this is that definition's clause by bimodules, in every monoidal category; equivalence with the clause by module categories is not claimed there; `M ⊗_B N ≅ A` means that some map `M ⊗ N ⟶ A` exhibits `A` as that tensor product; the two isomorphisms need not be compatible. -/
def IsBimoduleMoritaEquivalent {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : C)
    [MonObj A] [MonObj B] : Prop :=
  ∃ (M N : C) (P : BimoduleStructure A B M) (Q : BimoduleStructure B A N),
    (∃ π : M ⊗ N ⟶ A, P.IsTensorOver Q (BimoduleStructure.self A) π) ∧
      ∃ π : N ⊗ M ⟶ B, Q.IsTensorOver P (BimoduleStructure.self B) π

end TensorCat
