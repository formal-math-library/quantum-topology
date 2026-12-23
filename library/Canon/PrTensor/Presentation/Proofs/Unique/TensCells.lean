/-
The cells of two spaces that are presented as `Tens`.
-/
import Canon.Lemmas.FurtherNotions.KellyProduct.Composite
import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Invertible.Spaces
import Canon.PrTensor.Presentation.Proofs.Unique.Labels

/-!
# The cells of two presentations of `Tens`

Let the symmetric monoidal 3-categories `A` and `A'` both be presented as the Morita 3-category
`Tens` of tensor categories. In each dimension two cells of `Tens` label equivalent cells of `A`
exactly when they label equivalent cells of `A'`; identities have common labels and composites of
labelled cells have common labels. So the homotopy categories in each dimension are equivalent.

* `RefinedNotions.TensCells.isEquivalentObj_one_iff`, `isEquivalentObj_two_iff`: equivalence of
  labelled cells.
* `RefinedNotions.TensCells.isCompositeArrow_one`, `isCompositeArrow_two`: composites of labelled
  cells.
* `RefinedNotions.TensCells.nonempty_labelEquivalence_zero`, `nonempty_labelEquivalence_one`,
  `nonempty_labelEquivalence_two`: the homotopy categories.
-/

universe w w' u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace TensorCat PrTensor
open BraidedDualizability.Invertible (isEquivalentObj_of_isInvertibleArrow
  isEquivalentObj_of_composites isCompositeArrow_congr exists_inverse_arrows)

namespace RefinedNotions.TensCells

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{w'} 3} (P : TensPresentation k A)
  (P' : TensPresentation k A')

section Labels

/-- A composite of bimodule categories labels a composite of 1-morphisms. -/
theorem isCompositeArrow_one {B C D : TensCat k} {M : BimodCatB B C} {N : BimodCatB C D}
    {Q : BimodCatB B D} (c : BimodCatB.Composite M N Q) :
    IsCompositeArrow (A.obj (1 : ℕ)) (P.one M) (P.one N) (P.one Q) := by
  obtain ⟨t, a, b, d, hinv, -⟩ := P.one_hcomp B C D
  exact ⟨t ⟨(M, N, Q), c⟩, isEquivalentObj_of_isInvertibleArrow (hinv ⟨(M, N, Q), c⟩).1,
    isEquivalentObj_of_isInvertibleArrow (hinv ⟨(M, N, Q), c⟩).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv ⟨(M, N, Q), c⟩).2.2⟩

variable {C D : TensCat k}

/-- A composite of bimodule functors labels a composite of 2-morphisms. -/
theorem isCompositeArrow_two {M N Q : BimodCatB C D} (f : M ⟶ N) (g : N ⟶ Q) :
    IsCompositeArrow ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)) (P.two f) (P.two g)
      (P.two (f ≫ g)) := by
  obtain ⟨t, a, b, d, hinv, -⟩ := P.two_hcomp M N Q
  exact ⟨t (f, g), isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).1,
    isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).2.2⟩

/-- Two 2-morphisms are equivalent exactly when their bimodule functors are isomorphic. -/
theorem isEquivalentObj_two_iff {M N : BimodCatB C D} (f g : M ⟶ N) :
    IsEquivalentObj _ (P.two f) (P.two g) ↔ Nonempty (f ≅ g) := by
  have hX : IsCompleteNFoldSegal (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace
      (P.one M) (P.one N)) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete _ _) _ _
  have ht := fun p q => isCompleteNFoldSegal_homSpace hX p q
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ := exists_inverse_arrows hX h
    obtain ⟨η, hη⟩ := P.three_surjective a
    obtain ⟨θ, hθ⟩ := P.three_surjective b
    refine ⟨⟨η, θ, P.three_injective _ _ ?_, P.three_injective _ _ ?_⟩⟩
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (ht _ _)
        (isEquivalentObj_of_composites hX (P.three_comp η θ)
          (isCompositeArrow_congr hX hab hη.symm hθ.symm (.refl _ _))) (P.three_id f).symm
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (ht _ _)
        (isEquivalentObj_of_composites hX (P.three_comp θ η)
          (isCompositeArrow_congr hX hba hθ.symm hη.symm (.refl _ _))) (P.three_id g).symm
  · rintro ⟨e⟩
    have c := P.three_comp e.hom e.inv
    have c' := P.three_comp e.inv e.hom
    rw [e.hom_inv_id] at c
    rw [e.inv_hom_id] at c'
    exact isEquivalentObj_of_isCompositeArrow _ c c' (Quot.sound (P.three_id f))
      (Quot.sound (P.three_id g))

/-- Two 1-morphisms are equivalent exactly when their bimodule categories are. -/
theorem isEquivalentObj_one_iff (M N : BimodCatB C D) :
    IsEquivalentObj _ (P.one M) (P.one N) ↔
      ∃ (f : M ⟶ N) (g : N ⟶ M), Nonempty (f ≫ g ≅ 𝟙 M) ∧ Nonempty (g ≫ f ≅ 𝟙 N) := by
  have hX : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)) :=
    isCompleteNFoldSegal_homSpace P.complete _ _
  have ht := fun p q => isCompleteNFoldSegal_homSpace hX p q
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ := exists_inverse_arrows hX h
    obtain ⟨f, hf⟩ := P.two_essSurj a
    obtain ⟨g, hg⟩ := P.two_essSurj b
    refine ⟨f, g, (isEquivalentObj_two_iff P _ _).1 ?_, (isEquivalentObj_two_iff P _ _).1 ?_⟩
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (ht _ _)
        (isEquivalentObj_of_composites hX (isCompositeArrow_two P f g)
          (isCompositeArrow_congr hX hab hf.symm hg.symm (.refl _ _))) (P.two_id M).symm
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (ht _ _)
        (isEquivalentObj_of_composites hX (isCompositeArrow_two P g f)
          (isCompositeArrow_congr hX hba hg.symm hf.symm (.refl _ _))) (P.two_id N).symm
  · rintro ⟨f, g, h, h'⟩
    exact isEquivalentObj_of_isCompositeArrow _ (isCompositeArrow_two P f g)
      (isCompositeArrow_two P g f)
      ((Quot.sound ((isEquivalentObj_two_iff P _ _).2 h)).trans (Quot.sound (P.two_id M)))
      ((Quot.sound ((isEquivalentObj_two_iff P _ _).2 h')).trans (Quot.sound (P.two_id N)))

end Labels

/-- The homotopy categories of objects and 1-morphisms of `A` and `A'` are equivalent, by an
equivalence that takes labels to labels. -/
theorem nonempty_labelEquivalence_zero : Nonempty
    (LabelEquivalence (A.obj (1 : ℕ)) (A'.obj (1 : ℕ)) P.obj P'.obj P.one P'.one) :=
  nonempty_labelEquivalence P.complete P'.complete P.obj_essSurj P'.obj_essSurj P.one_essSurj
    P'.one_essSurj
    (fun M N => (isEquivalentObj_one_iff P M N).trans (isEquivalentObj_one_iff P' M N).symm)
    (fun C => ⟨_, P.one_regular C, P'.one_regular C⟩) fun M N => by
      obtain ⟨Q, ⟨c⟩⟩ := FurtherNotions.KellyProduct.exists_composite M N
      exact ⟨Q, isCompositeArrow_one P c, isCompositeArrow_one P' c⟩

variable {C D : TensCat k}

/-- The homotopy categories of 1- and 2-morphisms between two labelled objects are equivalent in the
same way. -/
theorem nonempty_labelEquivalence_one (C D : TensCat k) : Nonempty
    (LabelEquivalence ((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D))
      ((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)) P.one P'.one P.two P'.two) :=
  nonempty_labelEquivalence (isCompleteNFoldSegal_homSpace P.complete _ _)
    (isCompleteNFoldSegal_homSpace P'.complete _ _) P.one_essSurj P'.one_essSurj P.two_essSurj
    P'.two_essSurj
    (fun f g => (isEquivalentObj_two_iff P f g).trans (isEquivalentObj_two_iff P' f g).symm)
    (fun M => ⟨_, P.two_id M, P'.two_id M⟩)
    fun f g => ⟨_, isCompositeArrow_two P f g, isCompositeArrow_two P' f g⟩

/-- The homotopy categories of 2- and 3-morphisms between two labelled 1-morphisms are equivalent in
the same way. -/
theorem nonempty_labelEquivalence_two (M N : BimodCatB C D) : Nonempty
    (LabelEquivalence
      (((A.obj (1 : ℕ)).homSpace (P.obj C) (P.obj D)).homSpace (P.one M) (P.one N))
      (((A'.obj (1 : ℕ)).homSpace (P'.obj C) (P'.obj D)).homSpace (P'.one M) (P'.one N)) P.two
      P'.two P.three P'.three) :=
  nonempty_labelEquivalence
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete _ _) _ _)
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P'.complete _ _) _ _)
    P.two_essSurj P'.two_essSurj P.three_surjective P'.three_surjective
    (fun η θ => ⟨fun h => P.three_injective η θ h ▸ .refl _ _,
      fun h => P'.three_injective η θ h ▸ .refl _ _⟩)
    (fun f => ⟨_, P.three_id f, P'.three_id f⟩)
    fun η θ => ⟨_, P.three_comp η θ, P'.three_comp η θ⟩

end RefinedNotions.TensCells
