import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The pentagonator endomorphism of a braided category

A braided monoidal category is a monoidal 2-category with one object.  In its state sum the
triangles of a 4-simplex carry objects of the category, and the vectors at its five tetrahedra are
morphisms between tensor products of two of them.  They compose, with one braiding, to an
endomorphism, the trace of which is the 10j symbol.

## Main definitions

* `Published2.DouglasReutter.braidedPentagonPos`, `Published2.DouglasReutter.braidedPentagonNeg`:
  this endomorphism, for the two orientations of the 4-simplex.
-/

namespace Published2.DouglasReutter

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {X₀₁₂ X₁₂₃ X₂₃₄ X₀₁₃ X₀₂₃ X₁₂₄ X₁₃₄ X₀₁₄ X₀₂₄ X₀₃₄ : C}

/-- The *pentagonator endomorphism* of a positive 4-simplex with the vertices `0, …, 4` in the
delooping of a braided category, for ten objects `X i j k` on its triangles and five morphisms:
`a₄`, `a₂`, `a₀` in the positive associator spaces of the tetrahedra `0123`, `0134`, `1234` and
`b₃`, `b₁` in the negative ones of `0124`, `0234`.  With the associators left out it is the
composite

`X₀₃₄ X₀₂₃ X₀₁₂ ⟶ X₀₃₄ X₀₁₃ X₁₂₃ ⟶ X₀₁₄ X₁₃₄ X₁₂₃ ⟶ X₀₁₄ X₁₂₄ X₂₃₄ ⟶ X₀₂₄ X₀₁₂ X₂₃₄
  ⟶ X₀₂₄ X₂₃₄ X₀₁₂ ⟶ X₀₃₄ X₀₂₃ X₀₁₂`

of `a₄`, `a₂`, `a₀`, `b₃`, the braiding of `X₀₁₂` over `X₂₃₄`, and `b₁`.  In a ribbon category its
trace is the 10j symbol.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.66
See more: douglas-reutter-fusion-2-categories-4-manifolds p.43
Convention: in the delooping the composite `f ∘ g` is the tensor product of `f` and `g`, and the interchanger is the braiding. -/
def braidedPentagonPos (a₄ : X₀₂₃ ⊗ X₀₁₂ ⟶ X₀₁₃ ⊗ X₁₂₃) (a₂ : X₀₃₄ ⊗ X₀₁₃ ⟶ X₀₁₄ ⊗ X₁₃₄)
    (a₀ : X₁₃₄ ⊗ X₁₂₃ ⟶ X₁₂₄ ⊗ X₂₃₄) (b₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₂₄ ⊗ X₀₁₂)
    (b₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₃₄ ⊗ X₀₂₃) : X₀₃₄ ⊗ X₀₂₃ ⊗ X₀₁₂ ⟶ X₀₃₄ ⊗ X₀₂₃ ⊗ X₀₁₂ :=
  X₀₃₄ ◁ a₄ ≫ (α_ _ _ _).inv ≫ a₂ ▷ X₁₂₃ ≫ (α_ _ _ _).hom ≫ X₀₁₄ ◁ a₀ ≫ (α_ _ _ _).inv ≫
    b₃ ▷ X₂₃₄ ≫ (α_ _ _ _).hom ≫ X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).hom ≫ (α_ _ _ _).inv ≫ b₁ ▷ X₀₁₂ ≫
    (α_ _ _ _).hom

/-- The *pentagonator endomorphism* of a negative 4-simplex with the vertices `0, …, 4` in the
delooping of a braided category, for ten objects `X i j k` on its triangles and five morphisms:
`a₁`, `a₃` in the positive associator spaces of the tetrahedra `0234`, `0124` and `b₀`, `b₂`, `b₄`
in the negative ones of `1234`, `0134`, `0123`.  With the associators left out it is the composite

`X₀₃₄ X₀₂₃ X₀₁₂ ⟶ X₀₂₄ X₂₃₄ X₀₁₂ ⟶ X₀₂₄ X₀₁₂ X₂₃₄ ⟶ X₀₁₄ X₁₂₄ X₂₃₄ ⟶ X₀₁₄ X₁₃₄ X₁₂₃
  ⟶ X₀₃₄ X₀₁₃ X₁₂₃ ⟶ X₀₃₄ X₀₂₃ X₀₁₂`

of `a₁`, the inverse of the braiding of `X₀₁₂` over `X₂₃₄`, `a₃`, `b₀`, `b₂` and `b₄`.  In a ribbon
category its trace is the 10j symbol.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.66
See more: douglas-reutter-fusion-2-categories-4-manifolds p.43
Convention: in the delooping the composite `f ∘ g` is the tensor product of `f` and `g`, and the interchanger is the braiding. -/
def braidedPentagonNeg (a₁ : X₀₃₄ ⊗ X₀₂₃ ⟶ X₀₂₄ ⊗ X₂₃₄) (a₃ : X₀₂₄ ⊗ X₀₁₂ ⟶ X₀₁₄ ⊗ X₁₂₄)
    (b₀ : X₁₂₄ ⊗ X₂₃₄ ⟶ X₁₃₄ ⊗ X₁₂₃) (b₂ : X₀₁₄ ⊗ X₁₃₄ ⟶ X₀₃₄ ⊗ X₀₁₃)
    (b₄ : X₀₁₃ ⊗ X₁₂₃ ⟶ X₀₂₃ ⊗ X₀₁₂) : X₀₃₄ ⊗ X₀₂₃ ⊗ X₀₁₂ ⟶ X₀₃₄ ⊗ X₀₂₃ ⊗ X₀₁₂ :=
  (α_ _ _ _).inv ≫ a₁ ▷ X₀₁₂ ≫ (α_ _ _ _).hom ≫ X₀₂₄ ◁ (β_ X₀₁₂ X₂₃₄).inv ≫ (α_ _ _ _).inv ≫
    a₃ ▷ X₂₃₄ ≫ (α_ _ _ _).hom ≫ X₀₁₄ ◁ b₀ ≫ (α_ _ _ _).inv ≫ b₂ ▷ X₁₂₃ ≫ (α_ _ _ _).hom ≫
    X₀₃₄ ◁ b₄

end Published2.DouglasReutter
