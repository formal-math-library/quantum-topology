import Canon.Lemmas.TensorCat.Column.Indecomposable
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.CentreFunctor.Nondegenerate.Statements

/-!
# The centre of an indecomposable multifusion category is nondegenerate: proof

Proof of `TensorCat.drinfeldCenter_isFusion_and_hasTrivialMugerCenter`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- An indecomposable multifusion category is indecomposable as a monoidal category, a monoidal
equivalence being in particular a monoidal functor that is an equivalence. -/
theorem IsIndecomposableMultifusion.isIndecomposable {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (h : IsIndecomposableMultifusion k C) : MonoidalCategory.IsIndecomposable C :=
  ⟨h.2.1, fun C₁ C₂ _ _ _ _ ⟨e⟩ => h.2.2 C₁ C₂ e.toEquivalence.functor inferInstance⟩

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The centre of a nonzero indecomposable multifusion category in characteristic zero has a
simple unit object, is a braided fusion category and has trivial Müger centre.

Route: The published proof, for fusion categories, cites the theorem of Etingof, Nikshych and Ostrik
that the centre is factorizable and the equivalence of this with the triviality of its Müger centre.
The first departure is that the triviality is shown directly, by free half-braidings
(`TensorCat.DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`); the fusion property is
`TensorCat.DrinfeldCenter.isFusion_of_isFusion_of_charZero`. The second departure is the step from
multifusion to fusion categories, which the cited lines do not make: in an indecomposable category
every component of the unit object meets the column of a simple summand `U`
(`TensorCat.Column.exists_mem_of_isIndecomposable`), the column is then a module category to which
the double centralizer theorem applies, and its dual is the component of `U`, so the centre is
braided equivalent to that of this fusion category
(`TensorCat.Column.isBraidedEquivalent_center_diag`). -/
theorem drinfeldCenter_isFusion_and_hasTrivialMugerCenter_proved
    (hC : IsIndecomposableMultifusion k C) :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        DrinfeldCenter.IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)],
        DrinfeldCenter.IsInherited k C →
          Simple (𝟙_ (DrinfeldCenter C)) ∧ IsFusion k (DrinfeldCenter C) ∧
            HasTrivialMugerCenter (DrinfeldCenter C) := by
  have := hC.1
  refine ⟨⟨inferInstance, inferInstance, DrinfeldCenter.isInherited k C⟩, fun {P L} h => ?_⟩
  obtain rfl := DrinfeldCenter.IsInherited.preadditive_eq h
  obtain rfl := DrinfeldCenter.IsInherited.linear_eq h
  have hF := isFusion_center_of_isIndecomposable k hC.isIndecomposable
  exact ⟨IsFusion.simple_unit k (DrinfeldCenter C), hF,
    hasTrivialMugerCenter_center_of_isIndecomposable k hC.isIndecomposable⟩

end TensorCat
