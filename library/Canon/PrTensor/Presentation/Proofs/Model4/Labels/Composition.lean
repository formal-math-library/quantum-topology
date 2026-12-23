import Canon.PrTensor.Presentation.Proofs.Model4.Labels.CompositionInputs
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Identities
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictSpans
import Canon.PrTensor.Presentation.Proofs.TensPort.LabelTools

/-!
# Images of strict cells compose

Composites of strict cells of a sub-4-category of `BrTens`, sent along a map to a complete 4-fold
space, make the images of the cells compose as in `BrTens`. The images have names of their own, so
that the spaces of arrows between them are compared without unfolding the images.

## Main results

* `BraidedDualizability.BrTensModel.StrictCells4.Composites.matchesComposition_of_mapsObj`: named
  images that reach all cells match composition in the sense of
  `PrTensor.BrTensPresentation.MatchesComposition`.
-/

universe u v

noncomputable section

open CategoryTheory
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom Simplices IsComposite)
open PrTensor (SubBrTens CentralAlg CenteredBimod BimodCatB)
open PrTensor.BrTensPresentation (MatchesComposition)

namespace BraidedDualizability.BrTensModel

/-- The named images of the sides of a strict triangle compose. -/
theorem isCompositeArrow_of_mapsObj {n : ℕ} {G W : NUpleSimplicialSpace.{v} (n + 1)} {φ : G ⟶ W}
    (hW : IsCompleteNFoldSegal W) {x y z : G.Obj} {x' y' z' : W.Obj} {hx : MapsObj φ x x'}
    {hy : MapsObj φ y y'} {hz : MapsObj φ z z'} {f : (Hom x y).Object} {g : (Hom y z).Object}
    {h : (Hom x z).Object} {f' : (W.homSpace x' y').Obj} {g' : (W.homSpace y' z').Obj}
    {h' : (W.homSpace x' z').Obj} (hf : MapsObj (homToMapOfEq φ hx hy) f f')
    (hg : MapsObj (homToMapOfEq φ hy hz) g g') (hh : MapsObj (homToMapOfEq φ hx hz) h h')
    {σ : Simplices G 2} (hσ : IsComposite f g h σ) : TensorCat.IsCompositeArrow W f' g' h' := by
  subst hx hy hz hf hg hh
  exact Universe.isCompositeArrow_of_isComposite φ hW hσ

variable {k : Type u} [Field k] {S : SubBrTens k} {X : Canon.GammaSpace.{u + 1} 4}
  {W : NUpleSimplicialSpace.{u + 1} 4} {K : StrictCells4 S X} (hK : K.Composites)
  {φ : X.level 1 ⟶ W} (hW : IsCompleteNFoldSegal W) {obj : S.Obj → W.Obj}
  {one : ∀ {A B : S.Obj}, S.One A B → Obj (n := 2 + 1) (W.homSpace (obj A) (obj B))}
  {two : ∀ {A B : S.Obj} {C D : S.One A B}, S.Two C D →
    Obj (n := 1 + 1) ((W.homSpace (obj A) (obj B)).homSpace (one C) (one D))}
  {three : ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D}, S.Three M N →
    Obj (n := 0 + 1) (((W.homSpace (obj A) (obj B)).homSpace (one C) (one D)).homSpace
      (two M) (two N))}
  {four : ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {F G : S.Three M N},
    (F.1 ⟶ G.1) → ((((W.homSpace (obj A) (obj B)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three F) (three G)).Obj}
  (iobj : ∀ A, MapsObj φ (K.obj A) (obj A))
  (ione : ∀ {A B : S.Obj} (C : S.One A B),
    MapsObj (n := 2 + 1) (homToMapOfEq φ (iobj A) (iobj B)) (K.one C) (one C))
  (itwo : ∀ {A B : S.Obj} {C D : S.One A B} (M : S.Two C D),
    MapsObj (n := 1 + 1) (homToMapOfEq (homToMapOfEq φ (iobj A) (iobj B)) (ione C) (ione D))
      (K.two M) (two M))
  (ithree : ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} (F : S.Three M N),
    MapsObj (n := 0 + 1) (homToMapOfEq (homToMapOfEq (homToMapOfEq φ (iobj A) (iobj B)) (ione C)
      (ione D)) (itwo M) (itwo N)) (K.three F) (three F))
  (ifour : ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {F G : S.Three M N}
    (η : F.1 ⟶ G.1), MapsObj (homToMapOfEq (homToMapOfEq (homToMapOfEq (homToMapOfEq φ (iobj A)
      (iobj B)) (ione C) (ione D)) (itwo M) (itwo N)) (ithree F) (ithree G)) (K.four η) (four η))
  (hone : ∀ {A B : S.Obj} (x : Obj (n := 2 + 1) (W.homSpace (obj A) (obj B))),
    ∃ C : S.One A B, IsEquivalentObj _ (one C) x)
  (htwo : ∀ {A B : S.Obj} {C D : S.One A B}
    (x : Obj (n := 1 + 1) ((W.homSpace (obj A) (obj B)).homSpace (one C) (one D))),
    ∃ M : S.Two C D, IsEquivalentObj _ (two M) x)
  (hthree : ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D}
    (x : (((W.homSpace (obj A) (obj B)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj),
    ∃ F : S.Three M N, IsEquivalentObj _ (three F) x)
  (hfour : ∀ {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {F G : S.Three M N}
    (x : ((((W.homSpace (obj A) (obj B)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three F) (three G)).Obj),
    ∃ η : F.1 ⟶ G.1, IsEquivalentObj _ (four η) x)

include hK hW ifour hone htwo hthree hfour in
/-- Named images of strict cells that reach all cells compose as in `BrTens`, and the images of
identities are identities. -/
theorem StrictCells4.Composites.matchesComposition_of_mapsObj :
    MatchesComposition S W obj @one @two @three @four := by
  -- The clauses on identities follow from the others.
  have key {P Q : Prop} (p : P) (q : P → Q) : P ∧ Q := ⟨p, q p⟩
  refine key ?_ fun k₁ => .intro ?_ <| .intro ?_ <| key ?_ fun k₄ => .intro ?_ <|
    key ?_ fun k₆ => key ?_ fun k₇ => ?_
  · intro A B E
    exact isNaturalSpan_triangles hW (iobj A) (iobj B) (iobj E)
      (T := Σ p : S.One A B × S.One B E × S.One A E, CentralAlg.Composite p.1.1 p.2.1.1 p.2.2.1)
      (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
        S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.HComposite s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
      (fun τ => ione τ.1.1) (fun τ => ione τ.1.2.1) (fun τ => ione τ.1.2.2)
      (fun s => itwo s.1.1) (fun s => itwo s.1.2.1) (fun s => itwo s.1.2.2)
      (fun τ => hK.oneComp τ.2) (fun τ => hK.isComposite_oneComp τ.2)
      fun s => ⟨hK.twoHComp s.2, hK.faces_twoHComp s.2⟩
  · intro A B E C₁ D₁ C₂ D₂ CC DD cC cD
    exact isNaturalSpan_triangleHoms hW
      (T := Σ p : S.Two C₁ D₁ × S.Two C₂ D₂ × S.Two CC DD,
        CenteredBimod.HComposite p.1.1 p.2.1.1 cC cD p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          CenteredBimod.IsHInducedFunctor τ.2 τ'.2 s.1.1 s.2.1.1 s.2.2.1})
      (ione C₁) (ione D₁) (ione C₂) (ione D₂) (ione CC) (ione DD)
      (hK.isComposite_oneComp cC) (hK.isComposite_oneComp cD)
      (fun τ => itwo τ.1.1) (fun τ => itwo τ.1.2.1) (fun τ => itwo τ.1.2.2)
      (fun s => ithree s.1.1) (fun s => ithree s.1.2.1) (fun s => ithree s.1.2.2)
      (fun τ => hK.twoHComp τ.2) (fun τ => hK.faces_twoHComp τ.2) fun s => by
        obtain ⟨x, hx, -⟩ := hK.exists_threeHComp (fun _ => s.1.1.2) (fun _ => s.1.2.1.2)
          (fun _ => s.1.2.2.2) (isHInducedDiagram_const (J := Discrete PUnit.{u + 2}) s.2)
        exact ⟨x ⟨PUnit.unit⟩, hx _⟩
  · intro A B E C₁ D₁ C₂ D₂ CC DD cC cD M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃ h₁ h₂ h₃ h
    obtain ⟨x, hx, hω⟩ := hK.exists_threeHComp h₁ h₂ h₃ h
    exact isNaturalSpan_triangleCells hW (T := J) (S := fun i j => i ⟶ j)
      (hK.isComposite_oneComp cC) (hK.isComposite_oneComp cD)
      (itwo M) (itwo M') (itwo N) (itwo N') (itwo Q) (itwo Q')
      (hK.faces_twoHComp c) (hK.faces_twoHComp c') (fun j => ithree ⟨Φ₁.obj j, h₁ j⟩)
      (fun j => ithree ⟨Φ₂.obj j, h₂ j⟩) (fun j => ithree ⟨Φ₃.obj j, h₃ j⟩)
      (fun s => ifour (F := ⟨_, h₁ _⟩) (G := ⟨_, h₁ _⟩) (Φ₁.map s))
      (fun s => ifour (F := ⟨_, h₂ _⟩) (G := ⟨_, h₂ _⟩) (Φ₂.map s))
      (fun s => ifour (F := ⟨_, h₃ _⟩) (G := ⟨_, h₃ _⟩) (Φ₃.map s)) x hx hω
  · intro A B C D E
    exact isNaturalSpan_triangles_three (isCompleteNFoldSegal_homSpace hW _ _)
      (ione C) (ione D) (ione E)
      (T := Σ p : S.Two C D × S.Two D E × S.Two C E,
        CenteredBimod.Composite p.1.1 p.2.1.1 p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          BimodCatB.IsInducedFunctor τ.2.toComposite τ'.2.toComposite s.1.1.toHom
            s.2.1.1.toHom s.2.2.1.toHom})
      (fun τ => itwo τ.1.1) (fun τ => itwo τ.1.2.1) (fun τ => itwo τ.1.2.2)
      (fun s => ithree s.1.1) (fun s => ithree s.1.2.1) (fun s => ithree s.1.2.2)
      (fun τ => hK.twoComp τ.2) (fun τ => hK.isComposite_twoComp τ.2) fun s => by
        obtain ⟨x, hx, -⟩ := hK.exists_threeComp (fun _ => s.1.1.2) (fun _ => s.1.2.1.2)
          (fun _ => s.1.2.2.2) (isInducedDiagram_const (J := Discrete PUnit.{u + 2}) s.2)
        exact ⟨x ⟨PUnit.unit⟩, hx _⟩
  · intro A B C D E M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃ h₁ h₂ h₃ h
    obtain ⟨x, hx, hω⟩ := hK.exists_threeComp h₁ h₂ h₃ h
    exact isNaturalSpan_triangleHoms_three (isCompleteNFoldSegal_homSpace hW _ _)
      (T := J) (S := fun i j => i ⟶ j)
      (itwo M) (itwo M') (itwo N) (itwo N') (itwo Q) (itwo Q')
      (hK.isComposite_twoComp c) (hK.isComposite_twoComp c')
      (fun j => ithree ⟨Φ₁.obj j, h₁ j⟩) (fun j => ithree ⟨Φ₂.obj j, h₂ j⟩)
      (fun j => ithree ⟨Φ₃.obj j, h₃ j⟩)
      (fun s => ifour (F := ⟨_, h₁ _⟩) (G := ⟨_, h₁ _⟩) (Φ₁.map s))
      (fun s => ifour (F := ⟨_, h₂ _⟩) (G := ⟨_, h₂ _⟩) (Φ₂.map s))
      (fun s => ifour (F := ⟨_, h₃ _⟩) (G := ⟨_, h₃ _⟩) (Φ₃.map s)) x hx hω
  · intro A B C D M N Q
    exact isNaturalSpan_triangles_two
      (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hW _ _) _ _)
      (itwo M) (itwo N) (itwo Q)
      (T := S.Three M N × S.Three N Q) (S := fun p q => (p.1.1 ⟶ q.1.1) × (p.2.1 ⟶ q.2.1))
      (fun p => ithree p.1) (fun p => ithree p.2)
      (fun p => ithree ⟨p.1.1 ≫ p.2.1, S.three_comp p.1.2 p.2.2⟩)
      (fun s => ifour s.1) (fun s => ifour s.2)
      (fun {p q} s => ifour (F := ⟨p.1.1 ≫ p.2.1, S.three_comp p.1.2 p.2.2⟩)
        (G := ⟨q.1.1 ≫ q.2.1, S.three_comp q.1.2 q.2.2⟩)
        (Bicategory.whiskerRight s.1 p.2.1 ≫ Bicategory.whiskerLeft q.1.1 s.2))
      (fun p => hK.threeCompose p.1 p.2) (fun p => hK.isComposite_threeCompose p.1 p.2)
      fun s => hK.exists_whisker s.1 s.2
  · intro A B C D M N F G H η θ
    obtain ⟨σ, hσ⟩ := hK.exists_fourComp η θ
    exact isCompositeArrow_of_mapsObj (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace
      (isCompleteNFoldSegal_homSpace hW _ _) _ _) _ _) (ifour η) (ifour θ) (ifour (η ≫ θ)) hσ
  · refine isEquivalentObj_identities hW hone htwo hthree hfour ?_ ?_ ?_ k₇
    · intro A B E C D CD c
      exact exists_images_of_isNaturalSpan (k₁ A B E) ⟨(C, D, CD), c⟩
    · intro A B C D E M N Q c
      exact exists_images_of_isNaturalSpan (k₄ C D E) ⟨(M, N, Q), c⟩
    · intro A B C D M N Q F G
      exact exists_images_of_isNaturalSpan (k₆ M N Q) (F, G)

end BraidedDualizability.BrTensModel

end
