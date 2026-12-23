import Canon.TensorCat.DrinfeldCenter
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Coherence

/-!
# The dual half-braiding

Let `X` be an object of the Drinfeld centre of a monoidal category `C`, lying over an object
`Z` of `C`, and let `Z'` be a dual of `Z`, with coevaluation `𝟙_ C ⟶ Z ⊗ Z'` and evaluation
`Z' ⊗ Z ⟶ 𝟙_ C`.  The dual half-braiding is the family of isomorphisms `Z' ⊗ U ≅ U ⊗ Z'` that
are the transposes of the inverses of the half-braiding of `X`: the component at `U` is the
inverse `U ⊗ Z ⟶ Z ⊗ U` of the half-braiding of `X` with both strands of `Z` bent round, the
upper one by the coevaluation and the lower one by the evaluation.  With it `Z'` is an object of
the centre, and a dual of `X` there with the evaluation and coevaluation of `C`.

* `TensorCat.DrinfeldCenter.IsDualHalfBraiding X Z' g`: the family `g` of isomorphisms
  `Z' ⊗ U ≅ U ⊗ Z'` is the dual half-braiding of the dual `Z'` of the object under `X`.
-/

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory ExactPairing

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The family `g` of isomorphisms `Z' ⊗ U ≅ U ⊗ Z'`, one for each object `U` of `C`, is the
**dual half-braiding** on the dual `Z'` of the underlying object `Z` of the object `X` of the
Drinfeld centre: for every `U` the isomorphism `g U` is the composite

`Z' ⊗ U ⟶ Z' ⊗ U ⊗ Z ⊗ Z' ⟶ Z' ⊗ Z ⊗ U ⊗ Z' ⟶ U ⊗ Z'`

of the coevaluation `𝟙_ C ⟶ Z ⊗ Z'` placed on the right, the inverse of the half-braiding of
`X` at `U` in the middle, and the evaluation `Z' ⊗ Z ⟶ 𝟙_ C` on the left.

See more: egno-tensor-categories p.179
See more: egno-tensor-categories p.179
Convention: `Z'` is a right dual of `Z` in Mathlib's sense, with evaluation on `Z' ⊗ Z`: the left dual `Z*` of Etingof, Gelaki, Nikshych and Ostrik; half-braidings are `X ⊗ U ≅ U ⊗ X`, the inverses of that source's, so `g U` is the inverse of its `γ̄_U`, written with the pairing of `Z` alone. -/
def IsDualHalfBraiding (X : DrinfeldCenter C) (Z' : C) [ExactPairing ((forget C).obj X) Z']
    (g : ∀ U : C, Z' ⊗ U ≅ U ⊗ Z') : Prop :=
  ∀ U : C, (g U).hom =
    (𝟙 _ ⊗≫ (Z' ⊗ U) ◁ η_ ((forget C).obj X) Z' ⊗≫ Z' ◁ (halfBraiding X U).inv ▷ Z' ⊗≫
      ε_ ((forget C).obj X) Z' ▷ (U ⊗ Z') ⊗≫ 𝟙 _ : Z' ⊗ U ⟶ U ⊗ Z')

end DrinfeldCenter

end TensorCat
