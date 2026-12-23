import Canon.BraidedDualizability.Base.Proofs.Algebra
import Canon.BraidedDualizability.Base.Proofs.CenteredComposite
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.BraidedDualizability.Invertible
import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Invertible.Spaces

/-!
# Invertible objects of a presented `BrTens`, by cells

In every symmetric monoidal 4-category presented as a sub-4-category of `BrTens` two objects or two
morphisms are equivalent exactly when the cells that label them are, and the object of `X` is
invertible exactly when the product of `X` with some `Y` is Morita equivalent to the category of
vector spaces by central algebras.
-/

universe w u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat PrTensor

namespace BraidedDualizability.Invertible

variable {k : Type u} [Field k] {S : SubBrTens k}

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 4} (L : BrTensPresentation S A)

/-- A composite of central algebras labels a composite of arrows. -/
theorem isCompositeArrow_one {X Y Z : S.Obj} {C : S.One X Y} {D : S.One Y Z} {E : S.One X Z}
    (c : CentralAlg.Composite C.1 D.1 E.1) :
    IsCompositeArrow (A.obj (1 : ℕ)) (L.one C) (L.one D) (L.one E) := by
  obtain ⟨t, a, b, d, hinv, -⟩ := L.one_hcomp X Y Z
  exact ⟨t ⟨(C, D, E), c⟩, isEquivalentObj_of_isInvertibleArrow (hinv ⟨(C, D, E), c⟩).1,
    isEquivalentObj_of_isInvertibleArrow (hinv ⟨(C, D, E), c⟩).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv ⟨(C, D, E), c⟩).2.2⟩

/-- A composite of centered bimodule categories labels a composite of 2-morphisms. -/
theorem isCompositeArrow_two {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D} {N : S.Two D E}
    {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    IsCompositeArrow ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)) (L.two M) (L.two N)
      (L.two Q) := by
  obtain ⟨t, a, b, d, hinv, -⟩ := L.two_hcomp C D E
  exact ⟨t ⟨(M, N, Q), c⟩, isEquivalentObj_of_isInvertibleArrow (hinv ⟨(M, N, Q), c⟩).1,
    isEquivalentObj_of_isInvertibleArrow (hinv ⟨(M, N, Q), c⟩).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv ⟨(M, N, Q), c⟩).2.2⟩

/-- A composite of centered bimodule functors labels a composite of 3-morphisms. -/
theorem isCompositeArrow_three {X Y : S.Obj} {C D : S.One X Y} {M N Q : S.Two C D}
    (f : S.Three M N) (g : S.Three N Q) :
    IsCompositeArrow (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace (L.one C) (L.one D))
      (L.three f) (L.three g) (L.three ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩) := by
  obtain ⟨t, a, b, d, hinv, -⟩ := L.three_hcomp M N Q
  exact ⟨t (f, g), isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).1,
    isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).2.1,
    isEquivalentObj_of_isInvertibleArrow (hinv (f, g)).2.2⟩

/-- Two 3-morphisms are equivalent exactly when their functors are isomorphic. -/
theorem isEquivalentObj_three_iff {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (f g : S.Three M N) :
    IsEquivalentObj _ (L.three f) (L.three g) ↔ Nonempty (f.1 ≅ g.1) := by
  have hX : IsCompleteNFoldSegal ((((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace
      (L.one C) (L.one D)).homSpace (L.two M) (L.two N)) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace L.complete _ _) _ _) _ _
  have hid := fun h : S.Three M N => L.matchesComposition.2.2.2.2.2.2.2.2.2.2 h
  have ht := fun p q => isCompleteNFoldSegal_homSpace hX p q
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ := exists_inverse_arrows hX h
    obtain ⟨η, hη⟩ := L.four_surjective a
    obtain ⟨θ, hθ⟩ := L.four_surjective b
    refine ⟨⟨η, θ, L.four_injective _ _ ?_, L.four_injective _ _ ?_⟩⟩
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (ht _ _)
        (isEquivalentObj_of_composites hX (L.four_comp η θ)
          (isCompositeArrow_congr hX hab hη.symm hθ.symm (.refl _ _))) (hid f).symm
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (ht _ _)
        (isEquivalentObj_of_composites hX (L.four_comp θ η)
          (isCompositeArrow_congr hX hba hθ.symm hη.symm (.refl _ _))) (hid g).symm
  · rintro ⟨e⟩
    have c := L.four_comp (f := f) (g := g) (h := f) e.hom e.inv
    have c' := L.four_comp (f := g) (g := f) (h := g) e.inv e.hom
    rw [e.hom_inv_id] at c
    rw [e.inv_hom_id] at c'
    exact HigherCat.isEquivalentObj_of_isCompositeArrow _ c c' (Quot.sound (hid f))
      (Quot.sound (hid g))

/-- Two 2-morphisms are equivalent exactly when their centered bimodule categories are. -/
theorem isEquivalentObj_two_iff {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) :
    IsEquivalentObj _ (L.two M) (L.two N) ↔ IsEquivalentTwo S M N := by
  have hX : IsCompleteNFoldSegal (((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)).homSpace
      (L.one C) (L.one D)) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace L.complete _ _) _ _
  have hid := fun Q : S.Two C D => L.matchesComposition.2.2.2.2.2.2.2.2.2.1 Q
  have ht := fun p q => isCompleteNFoldSegal_homSpace hX p q
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ := exists_inverse_arrows hX h
    obtain ⟨f, hf⟩ := L.three_essSurj a
    obtain ⟨g, hg⟩ := L.three_essSurj b
    obtain ⟨η⟩ := (isEquivalentObj_three_iff L ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩
      ⟨𝟙 M.1, S.three_id M.2⟩).1 (isEquivalentObj_trans_of_isCompleteNFoldSegal (ht _ _)
        (isEquivalentObj_of_composites hX (isCompositeArrow_three L f g)
          (isCompositeArrow_congr hX hab hf.symm hg.symm (.refl _ _))) (hid M).symm)
    obtain ⟨ε⟩ := (isEquivalentObj_three_iff L ⟨g.1 ≫ f.1, S.three_comp g.2 f.2⟩
      ⟨𝟙 N.1, S.three_id N.2⟩).1 (isEquivalentObj_trans_of_isCompleteNFoldSegal (ht _ _)
        (isEquivalentObj_of_composites hX (isCompositeArrow_three L g f)
          (isCompositeArrow_congr hX hba hg.symm hf.symm (.refl _ _))) (hid N).symm)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (a := M.1) (b := N.1) (f := f.1) (g := g.1)
      η.symm ε, f.2, g.2⟩
  · rintro ⟨e, he, he'⟩
    let f : S.Three M N := ⟨e.hom, he⟩
    let g : S.Three N M := ⟨e.inv, he'⟩
    exact HigherCat.isEquivalentObj_of_isCompositeArrow _ (isCompositeArrow_three L f g)
      (isCompositeArrow_three L g f)
      ((Quot.sound ((isEquivalentObj_three_iff L _ ⟨𝟙 M.1, S.three_id M.2⟩).2
        ⟨e.unit.symm⟩)).trans (Quot.sound (hid M)))
      ((Quot.sound ((isEquivalentObj_three_iff L _ ⟨𝟙 N.1, S.three_id N.2⟩).2
        ⟨e.counit⟩)).trans (Quot.sound (hid N)))

/-- Two 1-morphisms are equivalent exactly when their central algebras are Morita equivalent. -/
theorem isEquivalentObj_one_iff {X Y : S.Obj} (C D : S.One X Y) :
    IsEquivalentObj _ (L.one C) (L.one D) ↔ IsEquivalentOne S C D := by
  have hX : IsCompleteNFoldSegal ((A.obj (1 : ℕ)).homSpace (L.obj X) (L.obj Y)) :=
    isCompleteNFoldSegal_homSpace L.complete _ _
  have hid := fun E : S.One X Y => L.matchesComposition.2.2.2.2.2.2.2.2.1 E
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ := exists_inverse_arrows hX h
    obtain ⟨M, hM⟩ := L.two_essSurj a
    obtain ⟨N, hN⟩ := L.two_essSurj b
    obtain ⟨P, ⟨p⟩⟩ := exists_centeredComposite M.1 N.1
    obtain ⟨Q, ⟨q⟩⟩ := exists_centeredComposite N.1 M.1
    refine ⟨M, N, ⟨P, S.two_composite p M.2 N.2⟩, ⟨Q, S.two_composite q N.2 M.2⟩, ⟨p⟩,
      (isEquivalentObj_two_iff L _ _).1 ?_, ⟨q⟩, (isEquivalentObj_two_iff L _ _).1 ?_⟩
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _)
        (isEquivalentObj_of_composites hX (isCompositeArrow_two L (Q := ⟨P, _⟩) p)
          (isCompositeArrow_congr hX hab hM.symm hN.symm (.refl _ _))) (hid C).symm
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hX _ _)
        (isEquivalentObj_of_composites hX (isCompositeArrow_two L (Q := ⟨Q, _⟩) q)
          (isCompositeArrow_congr hX hba hN.symm hM.symm (.refl _ _))) (hid D).symm
  · rintro ⟨M, N, P, Q, ⟨p⟩, hP, ⟨q⟩, hQ⟩
    exact HigherCat.isEquivalentObj_of_isCompositeArrow _ (isCompositeArrow_two L p)
      (isCompositeArrow_two L q)
      ((Quot.sound ((isEquivalentObj_two_iff L _ _).2 hP)).trans (Quot.sound (hid C)))
      ((Quot.sound ((isEquivalentObj_two_iff L _ _).2 hQ)).trans (Quot.sound (hid D)))

/-- Two objects are equivalent exactly when their braided tensor categories are Morita
equivalent. -/
theorem isEquivalentObj_obj_iff (X Y : S.Obj) :
    IsEquivalentObj (A.obj (1 : ℕ)) (L.obj X) (L.obj Y) ↔ IsEquivalentObject S X Y := by
  have hid := L.one_regular
  have ht := fun p q => isCompleteNFoldSegal_homSpace L.complete p q
  constructor
  · intro h
    obtain ⟨a, b, hab, hba⟩ := exists_inverse_arrows L.complete h
    obtain ⟨C, hC⟩ := L.one_essSurj a
    obtain ⟨D, hD⟩ := L.one_essSurj b
    obtain ⟨E, ⟨e⟩⟩ := exists_algComposite C.1 D.1
    obtain ⟨F, ⟨f⟩⟩ := exists_algComposite D.1 C.1
    refine ⟨C, D, ⟨E, S.one_composite e C.2 D.2⟩, ⟨F, S.one_composite f D.2 C.2⟩, ⟨e⟩,
      (isEquivalentObj_one_iff L _ _).1 ?_, ⟨f⟩, (isEquivalentObj_one_iff L _ _).1 ?_⟩
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (ht _ _)
        (isEquivalentObj_of_composites L.complete (isCompositeArrow_one L (E := ⟨E, _⟩) e)
          (isCompositeArrow_congr L.complete hab hC.symm hD.symm (.refl _ _))) (hid X).symm
    · exact isEquivalentObj_trans_of_isCompleteNFoldSegal (ht _ _)
        (isEquivalentObj_of_composites L.complete (isCompositeArrow_one L (E := ⟨F, _⟩) f)
          (isCompositeArrow_congr L.complete hba hD.symm hC.symm (.refl _ _))) (hid Y).symm
  · rintro ⟨C, D, E, F, ⟨e⟩, hE, ⟨f⟩, hF⟩
    exact HigherCat.isEquivalentObj_of_isCompositeArrow _ (isCompositeArrow_one L e)
      (isCompositeArrow_one L f)
      ((Quot.sound ((isEquivalentObj_one_iff L _ _).2 hE)).trans (Quot.sound (hid X)))
      ((Quot.sound ((isEquivalentObj_one_iff L _ _).2 hF)).trans (Quot.sound (hid Y)))

/-- A product of braided tensor categories labels a product of objects. -/
theorem isTensorObj_obj {X Y P : S.Obj} (T : BrTensCat.Product X.1 Y.1 P.1) :
    IsTensorObj A (L.obj X) (L.obj Y) (L.obj P) := by
  obtain ⟨-, t, a, b, c, -⟩ := L.matchesProduct.1
  exact ⟨(t ⟨(X, Y, P), T⟩).as, isEquivalentObj_of_hoCat_iso L.complete (a ⟨(X, Y, P), T⟩),
    isEquivalentObj_of_hoCat_iso L.complete (b ⟨(X, Y, P), T⟩),
    isEquivalentObj_of_hoCat_iso L.complete (c ⟨(X, Y, P), T⟩)⟩

/-- In every space presented as `S` the object of `X` is invertible exactly when `X` is invertible
in `S` by cells. -/
theorem isInvertibleObj_obj_iff (X : S.Obj) :
    IsInvertibleObj A (L.obj X) ↔ IsInvertibleObject S X := by
  have tr := fun {x y z : (A.obj (1 : ℕ)).Obj} =>
    isEquivalentObj_trans_of_isCompleteNFoldSegal (x := x) (y := y) (z := z) L.complete
  constructor
  · rintro ⟨y, p, e, hx, hy, hp⟩
    obtain ⟨Y, hY⟩ := L.obj_essSurj y
    obtain ⟨P, ⟨T⟩⟩ := exists_brProduct X.1 Y.1
    have h := tr ((isEquivalentObj_unit_iff L.symmetricMonoidal L.complete L.obj_vect e _).1 hp)
      (.refl _ _)
    have hP : IsEquivalentObj (A.obj (1 : ℕ)) (L.obj ⟨P, S.obj_product T X.2 Y.2⟩)
        (L.obj ⟨BrTensCat.vect k, S.obj_vect⟩) :=
      tr (isEquivalentObj_of_tensor L.symmetricMonoidal L.complete
        (isTensorObj_obj L (P := ⟨P, _⟩) T) ⟨p, hx, tr hy hY.symm, .refl _ _⟩) h
    exact ⟨Y, ⟨P, _⟩, ⟨T⟩, (isEquivalentObj_obj_iff L _ _).1 hP⟩
  · rintro ⟨Y, P, ⟨T⟩, hP⟩
    obtain ⟨p, hx, hy, hp⟩ := isTensorObj_obj L (X := X) (Y := Y) (P := P) T
    obtain ⟨-, e, -⟩ := id L.obj_vect
    refine ⟨L.obj Y, p, e, hx, hy,
      (isEquivalentObj_unit_iff L.symmetricMonoidal L.complete L.obj_vect e _).2 (tr hp ?_)⟩
    exact (isEquivalentObj_obj_iff L _ _).2 hP

end BraidedDualizability.Invertible
