/-
A fusion category Morita equivalent to the representations of the symmetric group on three
letters.
-/
import Canon.TensorCat.FusionMorita
import Canon.TensorCat.Simples
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.RepresentationTheory.FDRep

/-!
# The Morita partner of `Rep S₃` with six simple objects

* `TensorCat.exists_isMoritaEquivalent_fdRep_perm_three`: some fusion category with six classes
  of simple objects is Morita equivalent to the complex representations of the symmetric group
  on three letters.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **A Morita partner of `Rep S₃`.** There is a complex fusion category `D` with small morphism
sets and exactly six isomorphism classes of simple objects which is Morita equivalent to the
category of finite-dimensional complex representations of `S₃`, itself a fusion category: for an indecomposable finite semisimple `Rep S₃`-module category `M`, the category `D` is
linearly monoidally equivalent to the module endofunctors of `M` with the opposite composition.

Catalogue: qt-thm-w-ref-close-openvecs3moritareps3 -/
theorem exists_isMoritaEquivalent_fdRep_perm_three :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : Abelian D) (_ : Linear ℂ D)
      (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D),
      IsFusion ℂ D ∧ IsFusionMoritaEquivalent ℂ (FDRep ℂ (Equiv.Perm (Fin 3))) D ∧
        Nat.card (SimpleClass D) = 6 :=
  sorry

end TensorCat
