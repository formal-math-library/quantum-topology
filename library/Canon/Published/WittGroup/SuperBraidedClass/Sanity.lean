import Canon.Published.WittGroup.SuperBraidedClass
import Canon.TensorCat.SuperWittGroup.Sanity

/-!
# Tests for the monoid of braided fusion categories over super vector spaces

The quotient of the monoid by the relative centres is Witt equivalence over `sVec`, and the class of
a category times the class of its reverse is a relative centre; so the quotient is the super Witt
group. The category built from the Fibonacci category is not a relative centre, and some category is
not braided equivalent to its reverse.
-/

namespace Published.WittGroup.SuperBraidedClassSanity

universe v

open CategoryTheory MonoidalCategory TensorCat SuperBraidedClass

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- Every tensor product over `sVec` of `D` with a category over `sVec` carries an embedding of
`sVec` that makes its class the product of the classes. -/
theorem exists_mk_eq_mul (D Z : SuperBraidedFusionCat.{v, v} k) {P : Type (v + 1)} [Category.{v} P]
    [Preadditive P] [Linear k P] [MonoidalCategory P] [BraidedCategory P]
    (h : IsSuperTensorProduct k D.emb Z.emb P) :
    ∃ P' : SuperBraidedFusionCat.{v, v} k, IsBraidedEquivalent k P'.Obj P ∧
      mk D * mk Z = mk P' := by
  have hP := h.isFusion k
  obtain ⟨i, _, _, _, _, _, j, _, _, _, _, _, hc, ⟨hi⟩, hg⟩ := h.exists_pair k
  exact ⟨⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, D.emb ⋙ i,
    inferInstance, hP, inferInstance, inferInstance, inferInstance, inferInstance,
    essImage_comp_eq_mugerCenter_of_generation k D.emb Z.emb i j
      (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D)
      (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter Z) hc hi hg⟩, .refl k P,
    mk_mul_mk_eq_iff.2 h⟩

/-- Two categories over `sVec` are Witt equivalent exactly when their classes become equal after
multiplication with relative centres: the super Witt group is the quotient of the monoid by the
submonoid of relative centres. -/
theorem isSuperWittEquivalent_iff (D E : SuperBraidedFusionCat.{v, v} k) :
    IsSuperWittEquivalent k D.emb E.emb ↔
      ∃ x ∈ relativeCenters k, ∃ y ∈ relativeCenters k, mk D * x = mk E * y := by
  constructor
  · rintro ⟨-, -, Z₁, _, _, _, _, _, h₁, f₁, _, _, _, _, _, Z₂, _, _, _, _, _, h₂, f₂, _, _, _, _, _,
      P₁, _, _, _, _, _, P₂, _, _, _, _, _, hZ₁, hZ₂, hP₁, hP₂, hP⟩
    let W₁ : SuperBraidedFusionCat.{v, v} k := ⟨Z₁, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, f₁, inferInstance, h₁, inferInstance, inferInstance,
      inferInstance, inferInstance, hZ₁.essImage_eq_mugerCenter⟩
    let W₂ : SuperBraidedFusionCat.{v, v} k := ⟨Z₂, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, f₂, inferInstance, h₂, inferInstance, inferInstance,
      inferInstance, inferInstance, hZ₂.essImage_eq_mugerCenter⟩
    obtain ⟨Q₁, e₁, hQ₁⟩ := exists_mk_eq_mul D W₁ hP₁
    obtain ⟨Q₂, e₂, hQ₂⟩ := exists_mk_eq_mul E W₂ hP₂
    exact ⟨mk W₁, ⟨W₁, rfl, hZ₁⟩, mk W₂, ⟨W₂, rfl, hZ₂⟩,
      hQ₁.trans ((mk_eq_mk_iff.2 ((e₁.trans hP).trans e₂.symm)).trans hQ₂.symm)⟩
  · rintro ⟨_, ⟨Z₁, rfl, hZ₁⟩, _, ⟨Z₂, rfl, hZ₂⟩, h⟩
    obtain ⟨P, hP, hP'⟩ := exists_mk_mul_mk D Z₁
    exact ⟨SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D,
      SuperBraidedFusionCat.essImage_emb_eq_mugerCenter E,
      Z₁.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Z₁.emb, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance,
      Z₂.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Z₂.emb, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance,
      P.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      P.Obj, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hZ₁, hZ₂, hP, mk_mul_mk_eq_iff.1 (h.symm.trans hP'), .refl k P.Obj⟩

/-- The class of a category over `sVec` times the class of its reverse is a relative centre, so the
two are inverse to each other in the super Witt group. -/
theorem mk_mul_mk_superReverse_mem (D : SuperBraidedFusionCat.{v, v} k) :
    mk D * mk (superReverse D) ∈ relativeCenters k := by
  obtain ⟨P, hP, h⟩ := exists_mk_mul_mk D (superReverse D)
  exact ⟨P, h.symm, SuperBraidedFusionCat.isRelativeCenter_of_isSuperTensorProduct_reverse hP⟩

/-- Braided equivalent categories over `sVec` have the same class in the super Witt group. -/
theorem cls_eq_of_mk_eq {D E : SuperBraidedFusionCat.{v, v} k} (h : mk D = mk E) :
    SuperWittGroupSanity.cls D = SuperWittGroupSanity.cls E :=
  SuperWittGroupSanity.superWittClass_eq_of_isBraidedEquivalent D.emb
    (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D) E (mk_eq_mk_iff.1 h)

/-- The relative centres have the neutral class in the super Witt group. -/
theorem cls_eq_one_of_mk_mem {D : SuperBraidedFusionCat.{v, v} k} (h : mk D ∈ relativeCenters k) :
    SuperWittGroupSanity.cls D = 1 := by
  obtain ⟨E, hE, hE'⟩ := h
  rw [← cls_eq_of_mk_eq hE, SuperWittGroupSanity.cls_eq_one_of_isRelativeCenter E hE']

omit [IsAlgClosed k] [CharZero k] in
/-- Reversing the braiding twice gives the category back. -/
theorem superReverse_superReverse (D : SuperBraidedFusionCat.{v, v} k) :
    superReverse (superReverse D) = D :=
  rfl

/-- Not every braided fusion category over `sVec` is a relative centre: one built from the Fibonacci
category or from vector spaces is none. -/
theorem relativeCenters_ne_top : relativeCenters ℂ ≠ ⊤ := by
  obtain ⟨D, E, -, -, h⟩ := SuperWittGroupSanity.exists_cls_fib_ne
  intro htop
  refine h ?_
  rw [cls_eq_one_of_mk_mem (D := D) (by rw [htop]; trivial),
    cls_eq_one_of_mk_mem (D := E) (by rw [htop]; trivial)]

/-- Some braided fusion category over `sVec` is not braided equivalent to its reverse. -/
theorem exists_mk_superReverse_ne :
    ∃ D : SuperBraidedFusionCat.{0, 0} ℂ, mk (superReverse D) ≠ mk D := by
  obtain ⟨D, hD, h⟩ := SuperWittGroupSanity.exists_superWittClass_ne_inv
  refine ⟨D, fun hr => h ?_⟩
  exact (cls_eq_of_mk_eq hr).symm.trans (SuperWittGroupSanity.cls_reverse D)

end Published.WittGroup.SuperBraidedClassSanity
