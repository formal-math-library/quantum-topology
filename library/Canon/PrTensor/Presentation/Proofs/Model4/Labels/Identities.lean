import Canon.Bridge.Proofs.HigherCat.Cells.NaturalComposite
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Invertible.Spaces

/-!
# Identities among labels

In a complete space an arrow that leaves an identity unchanged under composition is an identity.
So where labels reach all cells and composites of cells label composites of arrows, identity
transformations, identity functors, identity centered bimodule categories and regular central
algebras label identities: composition with them returns the same cells.

## Main results

* `BraidedDualizability.BrTensModel.isEquivalentObj_four_id`, `isEquivalentObj_three_id`,
  `isEquivalentObj_two_regular`, `isEquivalentObj_one_regular`: labels of identities.
* `BraidedDualizability.BrTensModel.isEquivalentObj_identities`: the four together, from
  composites of labels (`exists_images_of_isNaturalSpan` gives these from natural spans).
-/

universe v u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat PrTensor
open TensorCat.TCPresentation (IsInvertibleArrow)
open PrTensor.BrTensPresentation (IsNaturalSpan)

namespace BraidedDualizability.BrTensModel

section General

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)}

/-- In a complete space an arrow is an identity if some arrow equivalent to an identity is a
composite of itself with it. -/
theorem isEquivalentObj_idHom_of_isCompositeArrow (h : IsCompleteNFoldSegal X) {x : X.Obj}
    {a r : (X.homSpace x x).Obj} (ha : IsEquivalentObj _ a (X.idHom x))
    (hc : IsCompositeArrow X a r a) : IsEquivalentObj _ r (X.idHom x) :=
  Invertible.isEquivalentObj_of_composites h (Bridge.isCompositeArrow_idHom h r).1
    (Invertible.isCompositeArrow_congr h hc ha (IsEquivalentObj.refl _ r) ha)

/-- A natural span has for each member of its family a witness with images equivalent to it;
for a span of composition these make composite arrows. -/
theorem exists_images_of_isNaturalSpan {P A B C : NUpleSimplicialSpace.{v} (n + 1)}
    {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C} {T : Type*} {S : T → T → Type*}
    {F : T → A.Obj × B.Obj × C.Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}
    (h : IsNaturalSpan α β γ F Fm) (τ : T) :
    ∃ t : P.Obj, IsEquivalentObj A (objMap α t) (F τ).1 ∧
      IsEquivalentObj B (objMap β t) (F τ).2.1 ∧ IsEquivalentObj C (objMap γ t) (F τ).2.2 := by
  obtain ⟨t, a, b, c, hinv, -⟩ := h
  exact ⟨t τ, Invertible.isEquivalentObj_of_isInvertibleArrow (hinv τ).1,
    Invertible.isEquivalentObj_of_isInvertibleArrow (hinv τ).2.1,
    Invertible.isEquivalentObj_of_isInvertibleArrow (hinv τ).2.2⟩

end General

variable {k : Type u} [Field k] {S : SubBrTens k} {W : NUpleSimplicialSpace.{v} 4}
  (hW : IsCompleteNFoldSegal W) {obj : S.Obj → Obj (n := 3 + 1) W}
  {one : ∀ {X Y : S.Obj}, S.One X Y → Obj (n := 2 + 1) (W.homSpace (obj X) (obj Y))}
  {two : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D → Obj (n := 1 + 1) ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D))}
  {three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
    S.Three M N → Obj (n := 0 + 1)
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N))}
  {four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) → ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three f) (three g)).Obj}
  (hone : ∀ {X Y : S.Obj} (x : Obj (n := 2 + 1) (W.homSpace (obj X) (obj Y))),
    ∃ C : S.One X Y, IsEquivalentObj _ (one C) x)
  (htwo : ∀ {X Y : S.Obj} {C D : S.One X Y}
    (x : Obj (n := 1 + 1) ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D))),
    ∃ M : S.Two C D, IsEquivalentObj _ (two M) x)
  (hthree : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (x : (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj),
    ∃ f : S.Three M N, IsEquivalentObj _ (three f) x)
  (hfour : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
    (x : ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three f) (three g)).Obj),
    ∃ η : f.1 ⟶ g.1, IsEquivalentObj _ (four η) x)

section

variable (hcomp₁ : ∀ {X Y Z : S.Obj} {C : S.One X Y} {D : S.One Y Z} {E : S.One X Z},
    CentralAlg.Composite C.1 D.1 E.1 → IsCompositeArrow W (one C) (one D) (one E))
  (hcomp₂ : ∀ {X Y : S.Obj} {C D E : S.One X Y} {M : S.Two C D} {N : S.Two D E} {Q : S.Two C E},
    CenteredBimod.Composite M.1 N.1 Q.1 →
      IsCompositeArrow (W.homSpace (obj X) (obj Y)) (two M) (two N) (two Q))
  (hcomp₃ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N Q : S.Two C D} (f : S.Three M N)
    (g : S.Three N Q), IsCompositeArrow ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D))
      (three f) (three g) (three ⟨f.1 ≫ g.1, S.three_comp f.2 g.2⟩))
  (hcomp₄ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g h : S.Three M N}
    (η : f.1 ⟶ g.1) (θ : g.1 ⟶ h.1), IsCompositeArrow _ (four η) (four θ) (four (η ≫ θ)))

include hW hfour hcomp₄ in
/-- Identity transformations label identities. -/
theorem isEquivalentObj_four_id {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    (f : S.Three M N) : IsEquivalentObj _ (four (𝟙 f.1))
      ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).idHom (three f)) := by
  obtain ⟨η, hη⟩ := hfour (f := f) (g := f)
    ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).idHom (three f))
  refine isEquivalentObj_idHom_of_isCompositeArrow
    (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace hW _ _) _ _) _ _) hη ?_
  have := hcomp₄ η (𝟙 f.1)
  rwa [Category.comp_id] at this

include hW hfour hcomp₄ in
/-- Isomorphic functors label equivalent 3-morphisms. -/
theorem isEquivalentObj_three_of_iso {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}
    {f g : S.Three M N} (e : f.1 ≅ g.1) : IsEquivalentObj _ (three f) (three g) := by
  have h := isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace hW (obj X) (obj Y)) (one C) (one D)) (two M) (two N)
  refine Invertible.isEquivalentObj_of_isInvertibleArrow (f := four e.hom) ⟨four e.inv, ?_, ?_⟩
  · refine Invertible.isCompositeArrow_congr h (hcomp₄ e.hom e.inv) (IsEquivalentObj.refl _ _)
      (IsEquivalentObj.refl _ _) ?_
    rw [e.hom_inv_id]
    exact isEquivalentObj_four_id (one := @one) (two := @two) (three := @three) (four := @four)
      hW hfour hcomp₄ f
  · refine Invertible.isCompositeArrow_congr h (hcomp₄ e.inv e.hom) (IsEquivalentObj.refl _ _)
      (IsEquivalentObj.refl _ _) ?_
    rw [e.inv_hom_id]
    exact isEquivalentObj_four_id (one := @one) (two := @two) (three := @three) (four := @four)
      hW hfour hcomp₄ g

include hW hthree hfour hcomp₃ hcomp₄ in
/-- Identity functors label identities. -/
theorem isEquivalentObj_three_id {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D) :
    IsEquivalentObj _ (three ⟨𝟙 M.1, S.three_id M.2⟩)
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).idHom (two M)) := by
  have h := isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hW (obj X) (obj Y))
    (one C) (one D)
  obtain ⟨f, hf⟩ := hthree (M := M) (N := M)
    (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).idHom (two M))
  exact isEquivalentObj_idHom_of_isCompositeArrow h hf
    (Invertible.isCompositeArrow_congr h (hcomp₃ f ⟨𝟙 M.1, S.three_id M.2⟩)
      (IsEquivalentObj.refl _ _) (IsEquivalentObj.refl _ _)
      (isEquivalentObj_three_of_iso (one := @one) (two := @two) (three := @three) (four := @four)
        hW hfour hcomp₄ (g := f) (Bicategory.rightUnitor f.1)))

include hW htwo hcomp₂ in
/-- Identity centered bimodule categories label identities. -/
theorem isEquivalentObj_two_regular {X Y : S.Obj} (C : S.One X Y) :
    IsEquivalentObj _ (two ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩)
      ((W.homSpace (obj X) (obj Y)).idHom (one C)) := by
  obtain ⟨M, hM⟩ := htwo (C := C) (D := C) ((W.homSpace (obj X) (obj Y)).idHom (one C))
  exact isEquivalentObj_idHom_of_isCompositeArrow (isCompleteNFoldSegal_homSpace hW _ _) hM
    (hcomp₂ (N := ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩)
      (CenteredBimod.Composite.ofRightAction M.1))

include hW hone hcomp₁ in
/-- Regular central algebras label identities. -/
theorem isEquivalentObj_one_regular (X : S.Obj) :
    IsEquivalentObj _ (one ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) (W.idHom (obj X)) := by
  obtain ⟨C, hC⟩ := hone (W.idHom (obj X))
  exact isEquivalentObj_idHom_of_isCompositeArrow hW hC
    (hcomp₁ (D := ⟨CentralAlg.regular X.1, S.one_regular X.2⟩)
      (CentralAlg.Composite.rightUnit C.1 (CentralAlg.Regular.canonical X.1)))

include hW hone htwo hthree hfour hcomp₁ hcomp₂ hcomp₃ hcomp₄ in
/-- The identity cells of every dimension label identities: the last clause of
`PrTensor.BrTensPresentation.MatchesComposition`. -/
theorem isEquivalentObj_identities :
    (∀ X : S.Obj,
      IsEquivalentObj _ (one ⟨CentralAlg.regular X.1, S.one_regular X.2⟩) (W.idHom (obj X))) ∧
    (∀ {X Y : S.Obj} (C : S.One X Y),
      IsEquivalentObj _ (two ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩)
        ((W.homSpace (obj X) (obj Y)).idHom (one C))) ∧
    (∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
      IsEquivalentObj _ (three ⟨𝟙 M.1, S.three_id M.2⟩)
        (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).idHom (two M))) ∧
    ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
      IsEquivalentObj _ (four (𝟙 f.1))
        ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
          (two M) (two N)).idHom (three f)) :=
  ⟨isEquivalentObj_one_regular (one := @one) hW hone hcomp₁,
    isEquivalentObj_two_regular (one := @one) (two := @two) hW htwo hcomp₂,
    isEquivalentObj_three_id (one := @one) (two := @two) (three := @three) (four := @four)
      hW hthree hfour hcomp₃ hcomp₄,
    isEquivalentObj_four_id (one := @one) (two := @two) (three := @three) (four := @four)
      hW hfour hcomp₄⟩

end

end BraidedDualizability.BrTensModel
