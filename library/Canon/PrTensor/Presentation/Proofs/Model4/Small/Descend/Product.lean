import Canon.Lemmas.HigherCat.ArrowsMonoidal
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Composition

/-!
# Products of labelled cells along maps of different universes

Labels whose monoidal product is that of the cells of a sub-4-category of BrTens keep it along a
family over `Γ` to a symmetric monoidal functor of another universe. The labels of the target are
given up to equality with the images of the labels of the source.

## Main results

* `BraidedDualizability.BrTensModel.Small.UTrans.matchesProduct`
-/

universe a b u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor

open TensorCat.TCPresentation (homSpaceArrow arrowsFunctor)

namespace BraidedDualizability.BrTensModel.Small.UTrans

variable {k : Type u} [Field k] (S : SubBrTens k) {A : SegalGamma ⥤ NUpleSimplicialSpace.{a} 4}
  {A₁ : SegalGamma ⥤ NUpleSimplicialSpace.{b} 4} {obj : S.Obj → (A.obj (1 : ℕ)).Obj}
  {obj₁ : S.Obj → (A₁.obj (1 : ℕ)).Obj}
  {one : ∀ {X Y : S.Obj}, S.One X Y → ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).Obj}
  {one₁ : ∀ {X Y : S.Obj}, S.One X Y → ((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).Obj}
  {two : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D → (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj}
  {two₁ : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D → (((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C) (one₁ D)).Obj}
  {three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
    S.Three M N → ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).Obj}
  {three₁ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
    S.Three M N → ((((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C)
      (one₁ D)).homSpace (two₁ M) (two₁ N)).Obj}
  {four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) → (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C)
      (one D)).homSpace (two M) (two N)).homSpace (three f) (three g)).Obj}
  {four₁ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) → (((((A₁.obj (1 : ℕ)).homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C)
      (one₁ D)).homSpace (two₁ M) (two₁ N)).homSpace (three₁ f) (three₁ g)).Obj}

/-- Labels whose product is that of the cells of `S` keep it along any family over `Γ` that
carries them to the labels of a symmetric monoidal target. -/
theorem matchesProduct (U : ∀ m, UTrans (A.obj m) (A₁.obj m))
    (hU : ∀ {m m'} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (A₁.map φ))
    (hA₁ : IsSymmetricMonoidal A₁) (hobj : ∀ X, (U _).obj (obj X) = obj₁ X)
    (hone : ∀ {X Y : S.Obj} (C : S.One X Y),
      ((U _).homSpace (hobj X) (hobj Y)).obj (one C) = one₁ C)
    (htwo : ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
      (((U _).homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).obj (two M) = two₁ M)
    (hthree : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N),
      ((((U _).homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace
        (htwo M) (htwo N)).obj (three F) = three₁ F)
    (hfour : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
      (η : f.1 ⟶ g.1),
      (((((U _).homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace
        (htwo M) (htwo N)).homSpace (hthree f) (hthree g)).obj (four η) = four₁ η)
    (h : BrTensPresentation.MatchesProduct S A obj @one @two @three @four) :
    BrTensPresentation.MatchesProduct S A₁ obj₁ @one₁ @two₁ @three₁ @four₁ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isSymmetricTensorFamily U hU hA₁ (fun τ => hobj τ.1.1) (fun τ => hobj τ.1.2.1)
      (fun τ => hobj τ.1.2.2) (fun τ τ' s => ⟨hone s.1.1, hone s.1.2.1, hone s.1.2.2⟩)
      (fun β => ⟨(U _).obj_idHom (hobj β.1.2.1), (U _).obj_idHom (hobj β.1.1),
        (U _).obj_idHom (hobj β.1.2.2)⟩) h₁
  · intro X Y X' Y' XX YY PX PY
    have c := fun P Q : S.Obj => (U (1 : ℕ)).commutes_homSpaceArrow (hobj P) (hobj Q)
    exact isSymmetricTensorFamily (A := A ⋙ arrowsFunctor 3) (A₁ := A₁ ⋙ arrowsFunctor 3)
      (fun m => (U m).curry _) (fun φ => (hU φ).curryMap _) hA₁.comp_arrowsFunctor
      (fun τ => obj_objMap_of_eq (c _ _) (hone τ.1.1))
      (fun τ => obj_objMap_of_eq (c _ _) (hone τ.1.2.1))
      (fun τ => obj_objMap_of_eq (c _ _) (hone τ.1.2.2))
      (fun τ τ' s =>
        ⟨obj_objMap_of_eq ((c _ _).homSpaceMap (hone _) (hone _) _ _) (htwo s.1.1),
          obj_objMap_of_eq ((c _ _).homSpaceMap (hone _) (hone _) _ _) (htwo s.1.2.1),
          obj_objMap_of_eq ((c _ _).homSpaceMap (hone _) (hone _) _ _) (htwo s.1.2.2)⟩)
      (fun β => β.elim) (h₂ PX PY)
  · intro X Y X' Y' XX YY C D C' D' PX PY CC DD PC PD
    have c := fun (P Q : S.Obj) (K L : S.One P Q) =>
      ((U (1 : ℕ)).commutes_homSpaceArrow (hobj P) (hobj Q)).arrowsOver (hone K) (hone L)
    exact isSymmetricTensorFamily (A := A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2)
      (A₁ := A₁ ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2)
      (fun m => ((U m).curry _).curry _) (fun φ => ((hU φ).curryMap _).curryMap _)
      hA₁.comp_arrowsFunctor.comp_arrowsFunctor
      (fun τ => obj_objMap_of_eq (c _ _ _ _) (htwo τ.1.1))
      (fun τ => obj_objMap_of_eq (c _ _ _ _) (htwo τ.1.2.1))
      (fun τ => obj_objMap_of_eq (c _ _ _ _) (htwo τ.1.2.2))
      (fun τ τ' s =>
        ⟨obj_objMap_of_eq ((c _ _ _ _).homSpaceMap (htwo _) (htwo _) _ _) (hthree s.1.1),
          obj_objMap_of_eq ((c _ _ _ _).homSpaceMap (htwo _) (htwo _) _ _) (hthree s.1.2.1),
          obj_objMap_of_eq ((c _ _ _ _).homSpaceMap (htwo _) (htwo _) _ _) (hthree s.1.2.2)⟩)
      (fun β => β.elim) (h₃ PC PD)
  · intro X Y X' Y' XX YY C D C' D' PX PY CC DD PC PD M N M' N' Q R E E'
    have c := fun {P Q : S.Obj} {K L : S.One P Q} (I J : S.Two K L) =>
      (((U (1 : ℕ)).commutes_homSpaceArrow (hobj P) (hobj Q)).arrowsOver (hone K)
        (hone L)).arrowsOver (htwo I) (htwo J)
    exact isSymmetricTensorFamily
      (A := A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (A₁ := A₁ ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (fun m => (((U m).curry _).curry _).curry _)
      (fun φ => (((hU φ).curryMap _).curryMap _).curryMap _)
      hA₁.comp_arrowsFunctor.comp_arrowsFunctor.comp_arrowsFunctor
      (fun τ => obj_objMap_of_eq (c _ _) (hthree τ.1.1))
      (fun τ => obj_objMap_of_eq (c _ _) (hthree τ.1.2.1))
      (fun τ => obj_objMap_of_eq (c _ _) (hthree τ.1.2.2))
      (fun τ τ' s =>
        ⟨obj_objMap_of_eq ((c _ _).homSpaceMap (hthree _) (hthree _) _ _) (hfour s.1.1),
          obj_objMap_of_eq ((c _ _).homSpaceMap (hthree _) (hthree _) _ _) (hfour s.1.2.1),
          obj_objMap_of_eq ((c _ _).homSpaceMap (hthree _) (hthree _) _ _) (hfour s.1.2.2)⟩)
      (fun β => β.elim) (h₄ E E')

end BraidedDualizability.BrTensModel.Small.UTrans
