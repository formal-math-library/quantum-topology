/-
Proof of Müger's theorem on the Drinfeld centre of a spherical fusion category.
-/
import Canon.TensorCat.DrinfeldCenter.Statements
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# Modularity of the Drinfeld centre of a spherical fusion category: proof

The proof of `TensorCat.DrinfeldCenter.isFusion_and_isModular` assembles the lemma files on the
Drinfeld centre: the centre is a fusion category (`isFusion_of_isFusion`), the pivotal
structure induced from `C` is spherical (`inducedPivotal`, `instIsSpherical`), its
dimension is the square of that of `C` (`categoryDim_eq_sq`), its Müger centre is trivial and
so it is modular (`isModular_pivotalTwist`), and its Gauss sums are the dimension of `C`
(`gaussSum_pivotalTwist_one`, `gaussSum_pivotalTwist_neg_one`).  These lemmas are stated for
the sum of the squared dimensions of the chosen representatives of the classes of simple
objects; this sum is the dimension of the category by
`CategoryTheory.IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace TensorCat

namespace DrinfeldCenter

open CategoryTheory MonoidalCategory

universe w v u

/-- **Müger's theorem.** The Drinfeld centre of a spherical fusion category of non-zero
dimension over an algebraically closed field, with the linear structure inherited from the
category, is a fusion category, spherical for the pivotal structure induced from the category,
of non-zero dimension, modular, of dimension the square of that of the category, and with both
Gauss sums equal to the dimension of the category.

Route: the first part follows Müger's Section 3. The linear structure, the direct sums and the split
idempotents of the centre (Lemmas 3.5 to 3.7) are `TensorCat.DrinfeldCenter.instLinear`, which is
the only inherited structure (`TensorCat.DrinfeldCenter.IsInherited.preadditive_eq` and
`TensorCat.DrinfeldCenter.IsInherited.linear_eq`), `CenterBiproduct.hasFiniteBiproducts` and
`CenterRetract.isIdempotentComplete`; the duals and the inherited spherical structure (Proposition
3.9) are `TensorCat.DrinfeldCenter.instRigidCategory`, `TensorCat.DrinfeldCenter.inducedPivotal`,
whose isomorphisms lie over the pivots of the category
(`TensorCat.DrinfeldCenter.forget_map_pivotalIso_hom`), and
`TensorCat.DrinfeldCenter.instIsSpherical`; the conditional expectation of Lemma 3.10 gives
`CenterAveraging.exists_comp_comp_eq`, in the place of Theorem 3.16. Departure: semisimplicity is
drawn from the von Neumann regularity of the morphisms of the centre
(`TensorCat.DrinfeldCenter.isFusion_of_regular`) and not from Lemma 3.12 and the trace form of
Lemmas 3.13 and 3.14; and Müger's Sections 4 and 5, the Morita equivalence with `C ⊠ Cᵒᵖ` and the
tube algebra, are replaced by the induction `V ↦ ⨁ᵢ Xᵢᘁ ⊗ V ⊗ Xᵢ` to the centre, left adjoint to the
forgetful functor (`CenterInduction.inductionHomEquiv`, after Kirillov and Balsam, Theorem 2.3). The
induction gives the finiteness of the set of classes of simple objects, the dimension `(dim C)^2`
(`CenterInduction.sum_sq_scalarDim_center`, in `TensorCat.DrinfeldCenter.categoryDim_eq_sq`), the
triviality of the Müger centre (`TensorCat.DrinfeldCenter.hasTrivialMugerCenter_of_isFusion`),
whence modularity by Müger's criterion, his Corollary 7.11
(`TensorCat.isModular_pivotalTwist_iff_categoryDim`), and the Gauss sums, from the traces of the two
kinks of the half-braiding of an induced object (`CenterInduction.leftTrace_rightPartialTrace_sigma`
and `CenterInduction.rightTrace_leftPartialTrace_tau`, in
`TensorCat.DrinfeldCenter.gaussSum_pivotalTwist_one` and
`TensorCat.DrinfeldCenter.gaussSum_pivotalTwist_neg_one`); both Gauss sums are computed in this way,
so the identity `Δ⁺ Δ⁻ = dim` of modular categories, which the proof of Müger's Proposition 5.18
quotes from the literature for `Δ⁺`, is not used. The lemmas named above are stated with the sum of
the squared dimensions of the representatives, chosen by `TensorCat.SimpleClass.out`, of the classes
of simple objects in Mathlib's sense. Over an algebraically closed field the simple objects of a
fusion category are the objects whose endomorphisms are the scalars (Schur's lemma and
semisimplicity), so that sum is the dimension of the category
(`CategoryTheory.IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass`); this is applied to
the category and to its centre, which is an additive spherical category by
`CategoryTheory.IsAdditiveSpherical.of_isFusion`. -/
theorem isFusion_and_isModular_proved (k : Type w) [Field k] [IsAlgClosed k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
    [IsFusion k C] (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    (∃ (_ : Preadditive (DrinfeldCenter C)) (_ : Linear k (DrinfeldCenter C)),
        IsInherited k C) ∧
      ∀ [Preadditive (DrinfeldCenter C)] [Linear k (DrinfeldCenter C)], IsInherited k C →
        letI : PivotalCategoryB (DrinfeldCenter C) := inducedPivotal C
        ∃ (_ : MonoidalPreadditive (DrinfeldCenter C))
          (_ : MonoidalLinear k (DrinfeldCenter C))
          (_ : IsAdditiveSpherical k (DrinfeldCenter C)),
          IsFusion k (DrinfeldCenter C) ∧
          IsAdditiveSpherical.categoryDim k (DrinfeldCenter C) ≠ 0 ∧
          IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) ∧
          IsAdditiveSpherical.categoryDim k (DrinfeldCenter C) =
            IsAdditiveSpherical.categoryDim k C ^ (2 : ℕ) ∧
          gaussSum k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) 1 =
            IsAdditiveSpherical.categoryDim k C ∧
          gaussSum k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) (-1) =
            IsAdditiveSpherical.categoryDim k C := by
  have hC := IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass k (C := C)
  rw [hC] at hdim
  refine ⟨⟨instPreadditive, instLinear k, isInherited k C⟩, fun {P} {L} h => ?_⟩
  obtain rfl : P = instPreadditive := h.preadditive_eq
  obtain rfl : L = instLinear k := h.linear_eq
  rw [hC]
  have hZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k inferInstance hdim
  have hA : IsAdditiveSpherical k (DrinfeldCenter C) := IsAdditiveSpherical.of_isFusion k
  refine ⟨inferInstance, inferInstance, hA, hZ, ?_,
    isModular_pivotalTwist k inferInstance hdim, ?_,
    gaussSum_pivotalTwist_one k inferInstance hdim,
    gaussSum_pivotalTwist_neg_one k inferInstance hdim⟩
  · rw [IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass k (C := DrinfeldCenter C)]
    exact categoryDim_ne_zero k inferInstance hdim
  · rw [IsAdditiveSpherical.categoryDim_eq_categoryDim_simpleClass k (C := DrinfeldCenter C)]
    exact categoryDim_eq_sq k inferInstance hdim

end DrinfeldCenter

end TensorCat
