/-
The quadruple dual formula for finite tensor categories.
-/
import Canon.TensorCat.Basic
import Canon.TensorCat.DistinguishedInvertible
import Canon.TensorCat.FiniteTensorCategory
import Canon.TensorCat.Invertible
import Canon.TensorCat.QuadrupleDual
import Mathlib.FieldTheory.Perfect

/-!
# The quadruple dual formula

In a finite tensor category over a perfect field the quadruple dual is monoidally isomorphic to
the conjugation by the distinguished invertible object.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]

/-- **The quadruple dual formula**. A finite tensor category over a perfect field whose unit has only
scalar endomorphisms, here with any choice of duals, has a distinguished invertible object `D`, simple, invertible and unique up
to isomorphism; the quadruple dual is an autoequivalence; and for `D⁻¹` a dual of `D` there is a
monoidal natural isomorphism `D ⊗ X ⊗ D⁻¹ ≅ X****`, equivalently `**X ≅ D⁻¹ ⊗ X** ⊗ D`.

Catalogue: qt-thm-w-quadruple-dual-formula-for-finite-tensor-categor

First proved or stated (we believe): Etingof, Ostrik (2003), Finite tensor categories [distinguished invertible object, conjecture]; Etingof, Nikshych, Ostrik (2004), An analogue of Radford's S^4 formula for finite tensor categories [algebraically closed field]; Douglas, Schommer-Pries, Snyder (2020), Dualizable tensor categories [perfect field].
See more: dsps-dualizable-tensor-categories p.77 -/
theorem exists_distinguishedInvertible_quadrupleDual (k : Type w) [Field k] [PerfectField k]
    [Linear k C] [IsTensor k C] (hC : IsFiniteTensorCategory k C) :
    (∃ D : C, IsDistinguishedInvertible D) ∧
      (quadrupleDual C).toFunctor.IsEquivalence ∧
      ∀ D : C, IsDistinguishedInvertible D →
        Simple D ∧ IsInvertible D ∧
        (∀ D' : C, IsDistinguishedInvertible D' → Nonempty (D ≅ D')) ∧
        (∀ (E : C) [ExactPairing D E],
          Nonempty (conjugationFunctor D E ≅ quadrupleDual C)) ∧
        ∀ (E : C) [ExactPairing E D],
          Nonempty (doubleLeftDual C ≅
            .of ((doubleRightDual C).toFunctor ⋙ (conjugationFunctor E D).toFunctor)) := sorry

end TensorCat
