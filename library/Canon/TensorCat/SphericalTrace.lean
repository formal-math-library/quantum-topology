/-
The trace of an endomorphism in a spherical category.
-/
import Canon.TensorCat.Pivotal

/-!
# The trace in a spherical category

In a spherical category with pivotal structure `ψ`, the trace of an endomorphism `f` of an
object `X` is the endomorphism `ev_{X*} ∘ ((ψ_X ∘ f) ⊗ id_{X*}) ∘ coev_X` of the unit object.
It is the left quantum trace of `ψ_X ∘ f : X → X**`, and it agrees with the right quantum
trace of `f ∘ ψ_X⁻¹ : X** → X` because the category is spherical.

`TensorCat.sphericalTrace f` is this trace.  In a pivotal category, spherical or not, the
same composite is `CategoryTheory.PivotalCategoryB.rightTrace f`, and the composite for the
right quantum trace is `CategoryTheory.PivotalCategoryB.leftTrace f`; the tests prove that
the three agree in a spherical category.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- The trace of an endomorphism `f` of an object `X` of a spherical category with pivotal
structure `ψ`: the endomorphism `ev_{X*} ∘ ((ψ_X ∘ f) ⊗ id_{X*}) ∘ coev_X` of the unit
object, the composite `1 → X ⊗ X* → X** ⊗ X* → 1` of the coevaluation of `X`, the morphism
`ψ_X ∘ f` on the factor `X`, and the evaluation of `X*`.

Convention: the dual `X*`, with `ev_X : X* ⊗ X → 1` and `coev_X : 1 → X ⊗ X*`, is Mathlib's right dual `Xᘁ`; composites are in diagrammatic order, `f ≫ g` for `g ∘ f`.

See more: egno-tensor-categories p.237
See more: egno-tensor-categories p.237 -/
def sphericalTrace {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] {X : C} (f : X ⟶ X) : End (𝟙_ C) :=
  η_ X (Xᘁ : C) ≫ (f ≫ (PivotalCategoryB.pivotalIso X).hom) ▷ (Xᘁ : C) ≫
    ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)

end TensorCat
