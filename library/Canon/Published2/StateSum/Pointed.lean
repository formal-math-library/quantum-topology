import Canon.StateSum.Model

/-!
# The state sum model of a pointed category

The simple objects of the category of `G`-graded vector spaces are the elements of the group `G`,
and the space of morphisms from `b` to `a ⊗ c` is a line if `b = a c` and zero otherwise. A
character `κ` of `G` gives the category a pivotal structure with dimensions `κ`. Its state sum model
has the elements of `G` as labels.

## Main definitions

* `Published2.StateSum.pointedModel κ`: the state sum model.
-/

open scoped TensorProduct

universe u v

namespace Published2.StateSum

open _root_.StateSum

open Classical in
/-- The **state sum model of the category of graded vector spaces**: the vector spaces graded by the
group `G`, in which `g` has the dimension `κ g`. The labels are the elements of `G`. A triangle
labelled `a`, `b`, `c` has one state if `b = a c` and no state otherwise, and its state space has
the states as a basis. A tetrahedron joins the states of its faces, if all four have one, with the
coefficient `(κ e)⁻¹` for the label `e` of the edge `(13)` if it is positively oriented, and with
`(κ b)⁻¹` for the label `b` of the edge `(02)` if not.

Original citation: Turaev, Virelizier, Monoidal Categories and Topological Field Theory.
See more: standard notion (graded vector spaces, Lischka, Generalised 6j symbols over the category of G-graded
vector spaces, arXiv:2409.09055)
See more: barrett-westbury-pl-invariants p.9
Convention: the category is spherical, as the second source asks, if `κ` has the values `1` and `-1`; the associativity of the tensor product is not twisted by a cocycle. -/
noncomputable def pointedModel {k : Type u} [Field k] {G : Type v} [Group G] (κ : G →* kˣ) :
    Model.{u, v, u} k G where
  H a b c := PLift (b = a * c) → k
  addCommGroup _ _ _ := inferInstance
  module _ _ _ := inferInstance
  finite _ _ _ := inferInstance
  pos a b c d e f := (κ e)⁻¹ • (LinearMap.mul' k k ∘ₗ TensorProduct.map
    (∑ h : PLift (f = d * b), LinearMap.proj h)
      (∑ h : PLift (b = c * a), LinearMap.proj h)).smulRight
      ((1 : PLift (e = d * c) → k) ⊗ₜ[k] (1 : PLift (f = e * a) → k))
  neg a b c d e f := (κ b)⁻¹ • (LinearMap.mul' k k ∘ₗ TensorProduct.map
    (∑ h : PLift (e = d * c), LinearMap.proj h)
      (∑ h : PLift (f = e * a), LinearMap.proj h)).smulRight
      ((1 : PLift (f = d * b) → k) ⊗ₜ[k] (1 : PLift (b = c * a) → k))

end Published2.StateSum
