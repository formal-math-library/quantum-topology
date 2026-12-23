import Canon.TensorCat.SemisimpleSpherical
import Canon.TensorCat.Unitary.CStarTensor

/-!
# The dimension given by a dagger

In a C*-tensor category with simple unit object the dagger gives an object with a conjugate a
dimension: the common squared norm of the two morphisms of a standard solution of the conjugate
equations.

## Main definitions

* `TensorCat.IsUnitaryDim X d`: `d` is the dimension of `X` given by the dagger.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- The real number `d` is the unitary dimension of the object `X`: the category `C` is a
C*-tensor category with simple unit object, and there is a normalised standard solution
`r : 𝟙 ⟶ Y ⊗ X`, `r̄ : 𝟙 ⟶ X ⊗ Y` of the conjugate equations with `r† r = r̄† r̄ = d`.

A solution is an exact pairing of `X` with `Y`, with coevaluation `r̄` and evaluation `r†`.  It is
standard when `X` and `Y` have finitely many simple summands `S i`, `T i`, embedded by isometries
`w i`, `v i` with orthogonal ranges whose projections add to the identity, each pair with a
solution `rᵢ`, `r̄ᵢ` of its own with `rᵢ† rᵢ = r̄ᵢ† r̄ᵢ`, and `r = ∑ᵢ (v i ⊗ w i) ∘ rᵢ`.  The
conjugate equations then determine `r̄`.

In a C*-tensor category every `f† ∘ f` is positive, so the squared norms `rᵢ† rᵢ` are positive
numbers that depend only on the simple objects, and `X` has at most one dimension.  In any other
monoidal category with a dagger no object has a dimension.

See more: muger-subfactors-categories-i p.12
See more: muger-subfactors-categories-i p.11
Convention: `r` is the dagger of the evaluation and `r̄` the coevaluation; an endomorphism of the unit object is read through `d • 𝟙`; the positive ∗-operation is the dagger of a C*-tensor category, which follows from `s* s = 0 → s = 0` when morphism spaces are finite-dimensional and orthogonal direct sums exist; simple means `End S = ℂ`. -/
def IsUnitaryDim (X : C) (d : ℝ) : Prop :=
  (IsCStarTensorCategory C ∧ IsSimpleObject ℂ (𝟙_ C)) ∧
  ∃ (Y : C) (P : ExactPairing X Y) (n : ℕ) (S T : Fin n → C) (w : ∀ i, S i ⟶ X)
    (v : ∀ i, T i ⟶ Y) (Q : ∀ i, ExactPairing (S i) (T i)),
    P.coevaluation' ≫ dagger P.coevaluation' = (d : ℂ) • 𝟙 (𝟙_ C) ∧
    dagger P.evaluation' ≫ P.evaluation' = (d : ℂ) • 𝟙 (𝟙_ C) ∧
    (∀ i, IsSimpleObject ℂ (S i) ∧ IsSimpleObject ℂ (T i)) ∧
    (∀ i, w i ≫ dagger (w i) = 𝟙 (S i)) ∧ (∀ i j, i ≠ j → w i ≫ dagger (w j) = 0) ∧
    ∑ i, dagger (w i) ≫ w i = 𝟙 X ∧
    (∀ i, v i ≫ dagger (v i) = 𝟙 (T i)) ∧ (∀ i j, i ≠ j → v i ≫ dagger (v j) = 0) ∧
    ∑ i, dagger (v i) ≫ v i = 𝟙 Y ∧
    (∀ i, (Q i).coevaluation' ≫ dagger (Q i).coevaluation' =
      dagger (Q i).evaluation' ≫ (Q i).evaluation') ∧
    dagger P.evaluation' = ∑ i, dagger (Q i).evaluation' ≫ (v i ⊗ₘ w i)

end TensorCat
