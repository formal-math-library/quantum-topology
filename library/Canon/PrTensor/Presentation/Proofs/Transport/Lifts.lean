import Canon.Lemmas.PrTensor.BrTensLabels
import Canon.Lemmas.PrTensor.TensLabels
import Canon.PrTensor.Presentation.Proofs.Transport.BrTensComposition
import Canon.PrTensor.Presentation.Proofs.Transport.BrTensProduct
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence
import Canon.PrTensor.Presentation.Proofs.Transport.Tens

/-!
# Lifts of the labels of cells

Along a levelwise trivial fibration from a symmetric monoidal complete fold Segal space, lifts of
the labels of all cells label the cells of the source.

## Main definitions

* `BraidedDualizability.Transport.brTensLabelsOfLifts`: labels by a sub-4-category of `BrTens`.
* `BraidedDualizability.Transport.tensLabelsOfLifts`: labels by the 3-category of tensor categories.
-/

universe u v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

namespace BraidedDualizability.Transport

variable {k : Type u} [Field k]

section BrTens

variable {S : SubBrTens k} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (b : A ⟶ B)
  (hb : ∀ m, IsLevelTrivialFibration (b.app m)) (hA : IsSymmetricMonoidalComplete A)
  (P : BrTensLabels S B) {obj : S.Obj → (A.obj (1 : ℕ)).Obj}
  {one : ∀ {X Y : S.Obj}, S.One X Y →
    Obj (n := 2 + 1) ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y))}
  {two : ∀ {X Y : S.Obj} {C D : S.One X Y}, S.Two C D →
    Obj (n := 1 + 1) (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D))}
  {three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
    Obj (n := 0 + 1) ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace
      (one C) (one D)).homSpace (two M) (two N))}
  {four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F G : S.Three M N},
    (F.1 ⟶ G.1) → (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three F) (three G)).Obj}
  (hobj : ∀ X, objMap (b.app (1 : ℕ)) (obj X) = P.obj X)
  (hone : ∀ {X Y : S.Obj} (C : S.One X Y),
    objMap (m := 2 + 1) (homSpaceMapOfEq (b.app (1 : ℕ)) (hobj X) (hobj Y)) (one C) = P.one C)
  (htwo : ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D), objMap (m := 1 + 1) (homSpaceMapOfEq
    (homSpaceMapOfEq (b.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (two M) = P.two M)
  (hthree : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N),
    objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
      (b.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N)) (three F) =
        P.three F)
  (hfour : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {F G : S.Three M N} (η : F.1 ⟶ G.1),
    objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
      (b.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N))
      (hthree F) (hthree G)) (four η) = P.four η)

/-- Labels by the cells of a sub-4-category of `BrTens`, given as lifts along a levelwise trivial
fibration. -/
abbrev brTensLabelsOfLifts : BrTensLabels S A :=
  have t₀ := hb (1 : ℕ)
  have t₁ := fun X Y : S.Obj => t₀.homSpaceMapOfEq (hobj X) (hobj Y)
  have t₂ := fun {X Y : S.Obj} (C D : S.One X Y) => (t₁ X Y).homSpaceMapOfEq (hone C) (hone D)
  have t₃ := fun {X Y : S.Obj} {C D : S.One X Y} (M N : S.Two C D) =>
    (t₂ C D).homSpaceMapOfEq (htwo M) (htwo N)
  have t₄ := fun {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F G : S.Three M N) =>
    (t₃ M N).homSpaceMapOfEq (hthree F) (hthree G)
  { obj := obj
    one := @one
    two := @two
    three := @three
    four := @four
    obj_essSurj := exists_label_of_fibration hobj t₀ P.obj_essSurj
    one_essSurj := fun {X Y} => exists_label_of_fibration hone (t₁ X Y) P.one_essSurj
    two_essSurj := fun {X Y C D} => exists_label_of_fibration htwo (t₂ C D) P.two_essSurj
    three_essSurj := fun {X Y C D M N} =>
      exists_label_of_fibration hthree (t₃ M N) P.three_essSurj
    four_surjective := fun {X Y C D M N F G} =>
      exists_label_of_fibration hfour (t₄ F G) P.four_surjective
    four_injective := fun {X Y C D M N F G} η θ h =>
      P.four_injective η θ (isEquivalentObj_named hfour h)
    four_discrete := fun {X Y C D M N} F G =>
      isHomotopyDiscrete_of_target ((t₄ F G).isWeakEquivalence_app _) (P.four_discrete F G)
    matchesComposition := matchesComposition_of_objMap b obj @one @two @three @four
      P.obj @P.one @P.two @P.three @P.four hobj @hone @htwo @hthree @hfour t₀ P.matchesComposition
    symmetricMonoidal := hA.1
    complete_values := hA.2
    obj_vect := isUnitObj_of_objMap b hb hA.1 (by rw [hobj]; exact P.obj_vect)
    matchesProduct := matchesProduct_of_objMap b obj @one @two @three @four
      P.obj @P.one @P.two @P.three @P.four hobj @hone @htwo @hthree @hfour hb hA
      ⟨P.symmetricMonoidal, P.complete_values⟩ P.matchesProduct }

end BrTens

section Tens

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (b : A ⟶ B)
  (hb : ∀ m, IsLevelTrivialFibration (b.app m)) (hA : IsSymmetricMonoidalComplete A)
  (P : TensLabels k B) {obj : TensCat k → (A.obj (1 : ℕ)).Obj}
  {one : ∀ {C D : TensCat k}, BimodCatB C D →
    Obj (n := 1 + 1) ((A.obj (1 : ℕ)).homSpace (obj C) (obj D))}
  {two : ∀ {C D : TensCat k} {M N : BimodCatB C D}, (M ⟶ N) →
    Obj (n := 0 + 1) (((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N))}
  {three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N}, (f ⟶ g) →
    ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
      (two f) (two g)).Obj}
  (hobj : ∀ C, objMap (b.app (1 : ℕ)) (obj C) = P.obj C)
  (hone : ∀ {C D : TensCat k} (M : BimodCatB C D),
    objMap (m := 1 + 1) (homSpaceMapOfEq (b.app (1 : ℕ)) (hobj C) (hobj D)) (one M) = P.one M)
  (htwo : ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N), objMap (m := 0 + 1)
    (homSpaceMapOfEq (homSpaceMapOfEq (b.app (1 : ℕ)) (hobj C) (hobj D)) (hone M) (hone N))
      (two f) = P.two f)
  (hthree : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η : f ⟶ g),
    objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (b.app (1 : ℕ)) (hobj C) (hobj D))
      (hone M) (hone N)) (htwo f) (htwo g)) (three η) = P.three η)

/-- Labels by the cells of the 3-category of tensor categories, given as lifts along a levelwise
trivial fibration. -/
abbrev tensLabelsOfLifts : TensLabels k A :=
  have t₀ := hb (1 : ℕ)
  have t₁ := fun C D : TensCat k => t₀.homSpaceMapOfEq (hobj C) (hobj D)
  have t₂ := fun {C D : TensCat k} (M N : BimodCatB C D) =>
    (t₁ C D).homSpaceMapOfEq (hone M) (hone N)
  have t₃ := fun {C D : TensCat k} {M N : BimodCatB C D} (f g : M ⟶ N) =>
    (t₂ M N).homSpaceMapOfEq (htwo f) (htwo g)
  { obj := obj
    one := @one
    two := @two
    three := @three
    obj_essSurj := exists_label_of_fibration hobj t₀ P.obj_essSurj
    one_essSurj := fun {C D} => exists_label_of_fibration hone (t₁ C D) P.one_essSurj
    two_essSurj := fun {C D M N} => exists_label_of_fibration htwo (t₂ M N) P.two_essSurj
    three_surjective := fun {C D M N f g} =>
      exists_label_of_fibration hthree (t₃ f g) P.three_surjective
    three_injective := fun η θ h => P.three_injective η θ (isEquivalentObj_named hthree h)
    three_discrete := fun {C D M N} f g =>
      isHomotopyDiscrete_of_target ((t₃ f g).isWeakEquivalence_app _) (P.three_discrete f g)
    labelsIdentities := TensPresentation.labelsIdentities_of_objMap b obj @one @two @three P.obj
      @P.one @P.two @P.three hobj @hone @htwo @hthree t₀ P.labelsIdentities
    matchesComposition := TensPresentation.matchesComposition_of_objMap b obj @one @two @three
      P.obj @P.one @P.two @P.three hobj @hone @htwo @hthree t₀ (hA.2 _) P.matchesComposition
    monoidal := hA
    obj_vect := isUnitObj_of_objMap b hb hA.1 (by rw [hobj]; exact P.obj_vect)
    matchesProduct := TensPresentation.matchesProduct_of_objMap b obj @one @two @three P.obj
      @P.one @P.two @P.three hobj @hone @htwo @hthree hb hA P.monoidal P.matchesProduct }

end Tens

end BraidedDualizability.Transport
