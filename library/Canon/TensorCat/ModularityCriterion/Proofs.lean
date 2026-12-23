/-
Proofs of Müger's modularity criterion in its two forms.
-/
import Canon.TensorCat.ModularityCriterion.Statements
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.PivotalTwistPremodular

/-!
# Modularity and the Müger centre: proofs

Both forms of the criterion are instances of
`TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter`, which is proved for
a pre-modular category with an arbitrary ribbon structure. For the spherical form the category
is first shown to be pre-modular for the twist `TensorCat.pivotalTwist C` of its spherical
structure: `TensorCat.isPremodular_pivotalTwist_of_surjective_algebraMap`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- In a pre-modular category over a field `F` whose dimension is not zero, the Müger centre is
trivial if and only if the category is modular.

Route: Müger's Lemma 2.15, `S² = dim C · C` for a trivial Müger centre, is
`ModularData.S_mul_S_apply_of_sum_dim_mul_S`, fed by his Lemma 2.4 (iii) in the form
`Pivotal.trace_monodromy_mul_eq_sum` and by his Lemma 2.13 for the whole category; the passage from
there to the invertibility of `S`, by the invertibility of `C` and `dim C ≠ 0`, is
`ModularData.isUnit_det_of_S_mul_S_apply`; the converse, which the source calls obvious, is the
forward half of `ModularData.isUnit_det_iff_sum_dim_sq_ne_zero_and_transparent_eq_one`: a
transparent simple object other than the unit makes two columns of `S` proportional. The whole is
assembled in `Pivotal.isUnit_det_trace_monodromy_iff` and
`TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter`. Departure: Lemma 2.13 is
not obtained from Proposition 2.5 but from the handle slide of Remark 2.17,
`Pivotal.sum_encircle_whiskerRight_comp_monodromy_of_decomposition`. -/
theorem hasTrivialMugerCenter_iff_isModular_proved {F : Type w} [Field F] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear F C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular F θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap F (End X)))
    (hdim : premodularDim F θ ≠ 0) :
    HasTrivialMugerCenter C ↔ IsModular F θ := by
  rw [isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter F θ hC hsplit]
  exact ⟨fun h => ⟨hdim, h⟩, fun h => h.2⟩

/-- A braided fusion category over a field `F` with a spherical structure and split simple
objects is modular if and only if its dimension is not zero and its Müger centre is trivial.

Route: the identity (7.2) of Müger's proof, by which the sum of the encircling loops weighted by the
dimensions absorbs the double braiding, is
`Pivotal.sum_encircle_whiskerRight_comp_monodromy_of_decomposition`; the equivalence of its
consequence with the invertibility of the S-matrix, the non-vanishing of the dimension of a modular
category, both quoted there from the literature, and the triviality of its Müger centre are
`ModularData.isUnit_det_iff_sum_dim_sq_ne_zero_and_transparent_eq_one`; the whole is assembled in
`TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter`. The twist of the
spherical structure is a ribbon structure by `TensorCat.isTwist_pivotalTwist` and
`TensorCat.isRibbon_pivotalTwist_of_isTwist`, put together in
`TensorCat.isRibbon_pivotalTwist_of_surjective_algebraMap`, which makes the category pre-modular for
this twist: `TensorCat.isPremodular_pivotalTwist_of_surjective_algebraMap`. -/
theorem isModular_pivotalTwist_iff_proved {F : Type w} [Field F] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear F C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion F C]
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap F (End X))) :
    IsModular F (pivotalTwist C pivotalIso pivotalIso_naturality) ↔
      premodularDim F (pivotalTwist C pivotalIso pivotalIso_naturality) ≠ 0 ∧
        HasTrivialMugerCenter C :=
  isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter F (pivotalTwist C
    pivotalIso pivotalIso_naturality)
    (isPremodular_pivotalTwist_of_surjective_algebraMap F fun X hX => (hsplit X hX).2) hsplit

end TensorCat
