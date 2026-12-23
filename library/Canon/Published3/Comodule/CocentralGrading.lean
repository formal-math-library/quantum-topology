/-
The grading of a category of comodules by a cocentral map to a group algebra.
-/
import Canon.Lemmas.Links3.Comodule.GroupGrading
import Canon.Lemmas.TensorCat.Grading
import Canon.Published3.Comodule.Cocentral

/-!
# Gradings of comodule categories by cocentral maps

A central subgroup `Z` of an algebraic group `G` splits every representation of `G` into the parts
on which `Z` acts by one of its characters. In terms of functions, the inclusion of `Z` is a
cocentral map from the Hopf algebra of `G` to that of `Z`, which is the group algebra of the group
of characters if `Z` is diagonalisable.

## Main definition

* `Published3.cocentralGrading`: the grading of the category of comodules over a bialgebra `H` by a
  group `Γ` that belongs to a cocentral map `H → k[Γ]`.
-/

noncomputable section

open TensorProduct Coalgebra

universe u v w

namespace Published3

variable {k : Type u} [Field k] {H : Type v} [Semiring H] [Bialgebra k H] {Γ : Type w} [Group Γ]

/-- The **grading** by a group `Γ` of the category of finite-dimensional comodules over a bialgebra
`H`, for a cocentral map `π` from `H` to the group algebra of `Γ`. A comodule `M` is homogeneous of
degree `a` if the coaction, followed by `π`, is `m ↦ m ⊗ a`.

See more: standard textbooks -/
def cocentralGrading (π : H →ₐc[k] MonoidAlgebra k Γ)
    (hπ : IsCocentral π.toCoalgHom) : TensorCat.Grading Γ (FDComod k H) :=
  TensorCat.Grading.ofTensorAdditive
    (component := fun a M => ∀ m : M, (π : H →ₗ[k] MonoidAlgebra k Γ).lTensor M (M.coact m) =
      m ⊗ₜ[k] MonoidAlgebra.single a (1 : k))
    (tensor_mem := fun hX hY =>
      FDComod.HasDegree.tensor (π : H →ₐ[k] MonoidAlgebra k Γ) hX hY)
    (eq_zero_of_ne := fun hgh _ _ hX hY f => by
      classical
      exact FDComod.HasDegree.hom_eq_zero hgh hX hY f)
    (exists_decomposition := fun M => by
      classical
      exact FDComod.exists_finite_decomposition_of_cocentral (CoalgHomClass.map_comp_comul π)
        (CoalgHomClass.counit_comp π) hπ M)
    (biproduct_mem := fun _ _ _ b hb h => FDComod.HasDegree.of_isBilimit b hb h)

end Published3
