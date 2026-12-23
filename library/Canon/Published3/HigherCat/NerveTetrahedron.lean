/-
The tetrahedra of the nerve of a bicategory.
-/
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Tetrahedra in a bicategory

The nerve of a bicategory has the objects as vertices and the morphisms as edges.  A triangle with
edges `f₀₁`, `f₁₂` and `f₀₂` is filled by a 2-morphism `f₀₁ ≫ f₁₂ ⟶ f₀₂`, not always invertible.
There are no further data: four triangles with the edges of a tetrahedron bound a simplex exactly
when their 2-morphisms satisfy an equation.

## Main definition

* `Published3.DuskinNerve.IsTetrahedron`: the equation of a tetrahedron.
-/

universe w v u

open CategoryTheory Bicategory

namespace Published3.DuskinNerve

variable {B : Type u} [Bicategory.{w, v} B] {X₀ X₁ X₂ X₃ : B}

/-- Four triangles of the nerve of a bicategory **bound a tetrahedron** when both ways to fill the
string of edges `f₀₁ ≫ f₁₂ ≫ f₂₃` up to the edge `f₀₃` agree: over the edge `f₀₂`, by the triangles
`012` and `023`, and over the edge `f₁₃`, by the triangles `123` and `013`.

See more: standard notion (Lurie, Kerodon, Section 2.3.1, the 3-simplices of the Duskin nerve)
Convention: the 2-morphism of a triangle goes from the composite of its two short edges to the long edge. -/
def IsTetrahedron {f₀₁ : X₀ ⟶ X₁} {f₁₂ : X₁ ⟶ X₂} {f₂₃ : X₂ ⟶ X₃} {f₀₂ : X₀ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃}
    {f₀₃ : X₀ ⟶ X₃} (θ₀₁₂ : f₀₁ ≫ f₁₂ ⟶ f₀₂) (θ₁₂₃ : f₁₂ ≫ f₂₃ ⟶ f₁₃) (θ₀₂₃ : f₀₂ ≫ f₂₃ ⟶ f₀₃)
    (θ₀₁₃ : f₀₁ ≫ f₁₃ ⟶ f₀₃) : Prop :=
  θ₀₁₂ ▷ f₂₃ ≫ θ₀₂₃ = (α_ f₀₁ f₁₂ f₂₃).hom ≫ f₀₁ ◁ θ₁₂₃ ≫ θ₀₁₃

end Published3.DuskinNerve
