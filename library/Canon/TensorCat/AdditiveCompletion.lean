/-
The completion of a linear monoidal category under finite direct sums, with its braiding, duals
and twist.
-/
import Canon.TensorCat.AdditiveCompletion.Basic

/-!
# Completion under finite direct sums of linear monoidal categories

The completion of a linear monoidal category under finite direct sums has the finite families of
objects as objects and the matrices of morphisms as morphisms; the tensor product of two families
is the family of the tensor products of their members.  Braidings, right duals and natural
automorphisms of the identity, such as twists, extend member by member.

* `TensorCat.additiveCompletion C`: the completed linear monoidal category, in the module
  `Canon.TensorCat.AdditiveCompletion.Basic`.
* `TensorCat.additiveCompletion.braidedCategory C`,
  `TensorCat.additiveCompletion.rightRigidCategory C`:
  the braiding and the right duals of the completion.
* `TensorCat.additiveCompletion.embedding C`: the inclusion by families with one member.
* `TensorCat.additiveTwist θ`: the automorphism of the identity functor induced by `θ`.
-/

universe w v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorCat

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon matCompletionLinear

variable {k : Type w} [Field k]

/-- Finite direct sums exist in the completion. -/
instance additiveCompletion.hasFiniteBiproducts (C : LinearMonoidalCat.{w, v, u} k) :
    Limits.HasFiniteBiproducts (additiveCompletion C) :=
  inferInstanceAs (Limits.HasFiniteBiproducts (additiveCompletion.Families C))

/-- The braiding of the completion of a braided `C`: between `(Xᵢ)` and `(Yⱼ)` it is the monomial
matrix of the braidings of `Xᵢ` and `Yⱼ`.

See more: standard textbooks -/
instance additiveCompletion.braidedCategory (C : LinearMonoidalCat.{w, v, u} k)
    [BraidedCategory C] : BraidedCategory (additiveCompletion C) :=
  inferInstanceAs (BraidedCategory (additiveCompletion.Families C))

/-- The right duals of the completion: the dual of `(Xᵢ)` is `(Xᵢᘁ)`, and the evaluation and
coevaluation are the sums of those of the members.

See more: standard textbooks -/
instance additiveCompletion.rightRigidCategory (C : LinearMonoidalCat.{w, v, u} k)
    [RightRigidCategory C] : RightRigidCategory (additiveCompletion C) :=
  inferInstanceAs (RightRigidCategory (additiveCompletion.Families C))

/-- The inclusion of `C` into its completion: an object goes to the family with that one member,
a morphism to the matrix with that one entry.  The functor underneath is Mathlib's
`CategoryTheory.Mat_.embedding`.

See more: standard textbooks -/
def additiveCompletion.embedding (C : LinearMonoidalCat.{w, v, u} k) :
    C ⥤ additiveCompletion C :=
  Mat_.embedding C.carrier

/-- The automorphism of the identity functor of the completion induced by an automorphism `θ` of
the identity functor of `C`, in use a twist: its component at `(Xᵢ)` is the diagonal matrix of
the `θ_{Xᵢ}`.

See more: standard textbooks
Convention: every natural automorphism `θ` is admitted; the axioms of a twist are not asked. -/
def additiveTwist {C : LinearMonoidalCat.{w, v, u} k} (θ : 𝟭 C ≅ 𝟭 C) :
    𝟭 (additiveCompletion C) ≅ 𝟭 (additiveCompletion C) :=
  Mat_.twist θ

/-- The induced automorphism of a ribbon structure is a ribbon structure. -/
theorem isRibbon_additiveTwist {C : LinearMonoidalCat.{w, v, u} k} [BraidedCategory C]
    [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) : IsRibbon (additiveTwist θ) :=
  Mat_.isRibbon_twist h

end TensorCat

end
