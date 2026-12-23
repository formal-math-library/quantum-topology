/-
The cells of two spaces that are presented as the same sub-4-category of `BrTens`.
-/
import Canon.PrTensor.Presentation.Proofs.Invertible.Cells
import Canon.PrTensor.Presentation.Proofs.Unique.Labels

/-!
# The cells of two presentations of the same sub-4-category

Let the symmetric monoidal 4-categories `A` and `A'` both be presented as the sub-4-category `S` of
`BrTens`. The cells of `S` label cells of `A` and cells of `A'`. In each dimension two labels give
equivalent cells of `A` exactly when they give equivalent cells of `A'`; identities have common
labels and composites of labelled cells have common labels. So the homotopy categories in each
dimension are equivalent.

* `RefinedNotions.BrTensCells.equivalent_one_iff`, `equivalent_two_iff`, `equivalent_three_iff`,
  `equivalent_four_iff`: equivalence of labelled cells.
* `RefinedNotions.BrTensCells.exists_one_id` and `exists_one_comp`, and the same for `two`, `three` and
  `four`: identities and composites.
* `RefinedNotions.BrTensCells.nonempty_labelEquivalence_zero`, `nonempty_labelEquivalence_one`,
  `nonempty_labelEquivalence_two`, `nonempty_labelEquivalence_three`: the homotopy categories.
-/

universe w w' u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace TensorCat PrTensor
  BraidedDualizability

namespace RefinedNotions.BrTensCells

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4}
  {A' : SegalGamma ⥤ NUpleSimplicialSpace.{w'} 4} (P : BrTensPresentation S A)
  (P' : BrTensPresentation S A')

section Equivalence

variable {X Y : S.Obj}

/-- Two central algebras label equivalent 1-morphisms of `A` exactly when they label equivalent
1-morphisms of `A'`. -/
theorem equivalent_one_iff (C D : S.One X Y) :
    IsEquivalentObj _ (P.one C) (P.one D) ↔ IsEquivalentObj _ (P'.one C) (P'.one D) :=
  (Invertible.isEquivalentObj_one_iff P C D).trans (Invertible.isEquivalentObj_one_iff P' C D).symm

variable {C D : S.One X Y}

/-- Two centered bimodule categories label equivalent 2-morphisms of `A` exactly when they label
equivalent 2-morphisms of `A'`. -/
theorem equivalent_two_iff (M N : S.Two C D) :
    IsEquivalentObj _ (P.two M) (P.two N) ↔ IsEquivalentObj _ (P'.two M) (P'.two N) :=
  (Invertible.isEquivalentObj_two_iff P M N).trans (Invertible.isEquivalentObj_two_iff P' M N).symm

variable {M N : S.Two C D}

/-- Two centered bimodule functors label equivalent 3-morphisms of `A` exactly when they label
equivalent 3-morphisms of `A'`. -/
theorem equivalent_three_iff (f g : S.Three M N) :
    IsEquivalentObj _ (P.three f) (P.three g) ↔ IsEquivalentObj _ (P'.three f) (P'.three g) :=
  (Invertible.isEquivalentObj_three_iff P f g).trans
    (Invertible.isEquivalentObj_three_iff P' f g).symm

/-- Two bimodule transformations label 4-morphisms in one path component of `A` exactly when they
do so in `A'`: only when they are equal. -/
theorem equivalent_four_iff {f g : S.Three M N} (η θ : f.1 ⟶ g.1) :
    IsEquivalentObj _ (P.four η) (P.four θ) ↔ IsEquivalentObj _ (P'.four η) (P'.four θ) :=
  ⟨fun h => P.four_injective η θ h ▸ .refl _ _, fun h => P'.four_injective η θ h ▸ .refl _ _⟩

end Equivalence

section Identities

variable (X Y : S.Obj)

/-- One central algebra labels the identity of the object of `X` in `A` and in `A'`. -/
theorem exists_one_id : ∃ C : S.One X X,
    IsEquivalentObj _ (P.one C) ((A.obj (1 : ℕ)).idHom (P.obj X)) ∧
      IsEquivalentObj _ (P'.one C) ((A'.obj (1 : ℕ)).idHom (P'.obj X)) :=
  ⟨_, P.one_regular X, P'.one_regular X⟩

variable {X Y}

/-- One centered bimodule category labels the identity of the 1-morphism of `C` in `A` and in
`A'`. -/
theorem exists_two_id (C : S.One X Y) : ∃ M : S.Two C C,
    IsEquivalentObj _ (P.two M) (((A.obj (1 : ℕ)).homSpace _ _).idHom (P.one C)) ∧
      IsEquivalentObj _ (P'.two M) (((A'.obj (1 : ℕ)).homSpace _ _).idHom (P'.one C)) :=
  ⟨_, P.two_regular C, P'.two_regular C⟩

variable {C D : S.One X Y}

/-- One centered bimodule functor labels the identity of the 2-morphism of `M` in `A` and in
`A'`. -/
theorem exists_three_id (M : S.Two C D) : ∃ f : S.Three M M,
    IsEquivalentObj _ (P.three f)
        ((((A.obj (1 : ℕ)).homSpace _ _).homSpace _ _).idHom (P.two M)) ∧
      IsEquivalentObj _ (P'.three f)
        ((((A'.obj (1 : ℕ)).homSpace _ _).homSpace _ _).idHom (P'.two M)) :=
  ⟨_, P.three_id M, P'.three_id M⟩

/-- One bimodule transformation labels the identity of the 3-morphism of `f` in `A` and in `A'`. -/
theorem exists_four_id {M N : S.Two C D} (f : S.Three M N) : ∃ η : f.1 ⟶ f.1,
    IsEquivalentObj _ (P.four η)
        (((((A.obj (1 : ℕ)).homSpace _ _).homSpace _ _).homSpace _ _).idHom (P.three f)) ∧
      IsEquivalentObj _ (P'.four η)
        (((((A'.obj (1 : ℕ)).homSpace _ _).homSpace _ _).homSpace _ _).idHom (P'.three f)) :=
  ⟨_, P.four_id f, P'.four_id f⟩

end Identities

section Composites

/-- The 1-morphisms of two central algebras have a composite with one label in `A` and in `A'`. -/
theorem exists_one_comp {X Y Z : S.Obj} (C : S.One X Y) (D : S.One Y Z) : ∃ E : S.One X Z,
    IsCompositeArrow _ (P.one C) (P.one D) (P.one E) ∧
      IsCompositeArrow _ (P'.one C) (P'.one D) (P'.one E) := by
  obtain ⟨E, ⟨e⟩⟩ := exists_algComposite C.1 D.1
  exact ⟨⟨E, S.one_composite e C.2 D.2⟩, Invertible.isCompositeArrow_one P e,
    Invertible.isCompositeArrow_one P' e⟩

variable {X Y : S.Obj}

/-- The 2-morphisms of two centered bimodule categories have a composite with one label in `A` and
in `A'`. -/
theorem exists_two_comp {C D E : S.One X Y} (M : S.Two C D) (N : S.Two D E) : ∃ Q : S.Two C E,
    IsCompositeArrow _ (P.two M) (P.two N) (P.two Q) ∧
      IsCompositeArrow _ (P'.two M) (P'.two N) (P'.two Q) := by
  obtain ⟨Q, ⟨q⟩⟩ := exists_centeredComposite M.1 N.1
  exact ⟨⟨Q, S.two_composite q M.2 N.2⟩, Invertible.isCompositeArrow_two P q,
    Invertible.isCompositeArrow_two P' q⟩

variable {C D : S.One X Y}

/-- The 3-morphisms of two centered bimodule functors have a composite with one label in `A` and in
`A'`. -/
theorem exists_three_comp {M N Q : S.Two C D} (f : S.Three M N) (g : S.Three N Q) :
    ∃ h : S.Three M Q, IsCompositeArrow _ (P.three f) (P.three g) (P.three h) ∧
      IsCompositeArrow _ (P'.three f) (P'.three g) (P'.three h) :=
  ⟨_, Invertible.isCompositeArrow_three P f g, Invertible.isCompositeArrow_three P' f g⟩

/-- The 4-morphisms of two bimodule transformations have a composite with one label in `A` and in
`A'`. -/
theorem exists_four_comp {M N : S.Two C D} {f g h : S.Three M N} (η : f.1 ⟶ g.1) (θ : g.1 ⟶ h.1) :
    ∃ ζ : f.1 ⟶ h.1, IsCompositeArrow _ (P.four η) (P.four θ) (P.four ζ) ∧
      IsCompositeArrow _ (P'.four η) (P'.four θ) (P'.four ζ) :=
  ⟨_, P.four_comp η θ, P'.four_comp η θ⟩

end Composites

section HomotopyCategories

/-- The homotopy categories of objects and 1-morphisms of `A` and `A'` are equivalent, by an
equivalence that takes labels to labels. -/
theorem nonempty_labelEquivalence_zero : Nonempty
    (LabelEquivalence (A.obj (1 : ℕ)) (A'.obj (1 : ℕ)) P.obj P'.obj P.one P'.one) :=
  nonempty_labelEquivalence P.complete P'.complete P.obj_essSurj P'.obj_essSurj P.one_essSurj
    P'.one_essSurj (equivalent_one_iff P P') (exists_one_id P P') (exists_one_comp P P')

/-- The homotopy categories of 1- and 2-morphisms between two labelled objects are equivalent in the
same way. -/
theorem nonempty_labelEquivalence_one (X Y : S.Obj) : Nonempty
    (LabelEquivalence ((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y))
      ((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)) P.one P'.one P.two P'.two) :=
  nonempty_labelEquivalence (isCompleteNFoldSegal_homSpace P.complete _ _)
    (isCompleteNFoldSegal_homSpace P'.complete _ _) P.one_essSurj P'.one_essSurj P.two_essSurj
    P'.two_essSurj (equivalent_two_iff P P') (exists_two_id P P') (exists_two_comp P P')

/-- The homotopy categories of 2- and 3-morphisms between two labelled 1-morphisms are equivalent in
the same way. -/
theorem nonempty_labelEquivalence_two {X Y : S.Obj} (C D : S.One X Y) : Nonempty
    (LabelEquivalence
      (((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D))
      (((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one C) (P'.one D)) P.two
      P'.two P.three P'.three) :=
  nonempty_labelEquivalence
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete _ _) _ _)
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P'.complete _ _) _ _)
    P.two_essSurj P'.two_essSurj P.three_essSurj P'.three_essSurj (equivalent_three_iff P P')
    (exists_three_id P P') (exists_three_comp P P')

/-- The homotopy categories of 3- and 4-morphisms between two labelled 2-morphisms are equivalent in
the same way. -/
theorem nonempty_labelEquivalence_three {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) :
    Nonempty (LabelEquivalence
      ((((A.obj (1 : ℕ)).homSpace (P.obj X) (P.obj Y)).homSpace (P.one C) (P.one D)).homSpace
        (P.two M) (P.two N))
      ((((A'.obj (1 : ℕ)).homSpace (P'.obj X) (P'.obj Y)).homSpace (P'.one C) (P'.one D)).homSpace
        (P'.two M) (P'.two N)) (R := fun f g : S.Three M N => f.1 ⟶ g.1) P.three P'.three P.four
      P'.four) :=
  nonempty_labelEquivalence
    (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P.complete _ _) _ _) _ _)
    (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace P'.complete _ _) _ _) _ _)
    P.three_essSurj P'.three_essSurj P.four_surjective P'.four_surjective (equivalent_four_iff P P')
    (exists_four_id P P') (exists_four_comp P P')

end HomotopyCategories

end RefinedNotions.BrTensCells
