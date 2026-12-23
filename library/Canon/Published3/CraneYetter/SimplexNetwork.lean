/-
The networks of a 4-simplex.
-/
import Canon.CraneYetter.FifteenJ

/-!
# The networks of a 4-simplex

The weight of a coloured 4-simplex in the state sum of Crane, Kauffman and Yetter is the value of a
closed network in a ribbon category.  The network has a strand for each of the ten triangles of the
4-simplex and a coupon, to which four strands are attached, for each of its five tetrahedra.

## Main definitions

* `Published3.simplexNetwork`: the value of the network of a positive 4-simplex, as a function of
  the morphisms on its coupons.
* `Published3.simplexNetworkMirror`: the value of the network of a negative 4-simplex.
-/

namespace Published3

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {X₀₁₂ X₀₁₃ X₀₁₄ X₀₂₃ X₀₂₄ X₀₃₄ X₁₂₃ X₁₂₄ X₁₃₄ X₂₃₄ : C}

/-- The value of the **network of a positive 4-simplex** with the vertices `0, 1, 2, 3, 4`, whose
triangles are coloured by the objects `Xᵢⱼₖ`.  The coupons of the tetrahedra `0123`, `0134` and
`1234` carry the morphisms `u₄`, `u₂` and `u₀`, from the faces without the second or the fourth
vertex of the tetrahedron to the other two; those of `0124` and `0234` are rotated by a half turn
and carry morphisms `d₃` and `d₁` of the dual objects.  Each strand joins the coupons of the two
tetrahedra with its triangle, and that of `123` passes over two strands at the coupon of `0134`.

See more: crane-kauffman-yetter-state-sum p.20
See more: crane-kauffman-yetter-state-sum p.22
Convention: the coupons are dumbbells in the source, whose ends carry basis vectors; here any morphisms are allowed. -/
def simplexNetwork (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃) (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄)
    (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄) (d₃ : (X₀₁₂ ⊗ X₀₂₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₂₄)ᘁ)
    (d₁ : (X₀₂₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₂₄ ⊗ X₂₃₄)ᘁ) : End (𝟙_ C) :=
  CraneYetter.fifteenJ.network θ u₄ u₂ u₀ d₃ d₁

/-- The value of the **network of a negative 4-simplex**: the mirror image of the network of a
positive one, with the dual of each object and of each morphism.  The coupons of `0234` and `0124`
carry the morphisms `u₁` and `u₃`, and those of `1234`, `0134` and `0123` the morphisms `d₀`, `d₂`
and `d₄` of the dual objects.

See more: crane-kauffman-yetter-state-sum p.20
Convention: the coupons are dumbbells in the source, whose ends carry basis vectors; here any morphisms are allowed. -/
def simplexNetworkMirror (u₁ : X₀₂₃ ⊗ X₀₃₄ ⟶ X₀₂₄ ⊗ X₂₃₄) (u₃ : X₀₁₂ ⊗ X₀₂₄ ⟶ X₀₁₄ ⊗ X₁₂₄)
    (d₀ : (X₁₂₃ ⊗ X₁₃₄)ᘁ ⟶ (X₁₂₄ ⊗ X₂₃₄)ᘁ) (d₂ : (X₀₁₃ ⊗ X₀₃₄)ᘁ ⟶ (X₀₁₄ ⊗ X₁₃₄)ᘁ)
    (d₄ : (X₀₁₂ ⊗ X₀₂₃)ᘁ ⟶ (X₀₁₃ ⊗ X₁₂₃)ᘁ) : End (𝟙_ C) :=
  CraneYetter.fifteenJ.networkMirror θ u₁ u₃ d₀ d₂ d₄

end Published3
