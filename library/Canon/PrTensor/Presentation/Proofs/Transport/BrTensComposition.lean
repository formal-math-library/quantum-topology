import Canon.PrTensor.Presentation.Proofs.Transport.BrTensProduct

/-!
# Composition of labels of `BrTens` along maps

Named images of labels that compose as in `BrTens` compose so, and levelwise trivial fibrations
reflect this.

The levels of spaces of arrows are spelled `n + 1` (`Obj (n := 1 + 1)` rather than at `2`) where
their objects bound further spaces of arrows: a mixture makes definitional checks unfold them.

## Main results

* `BraidedDualizability.Transport.matchesComposition_objMap`,
  `BraidedDualizability.Transport.matchesComposition_of_objMap`
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor
open TensorCat (IsCompositeArrow)
open PrTensor.BrTensPresentation (MatchesComposition IsNaturalSpan)

noncomputable section

namespace BraidedDualizability.Transport

section Squares

variable {n : ℕ}

/-- A map of first slices keeps commuting squares. -/
theorem curryMap_app_comm {P P' A A' : NUpleSimplicialSpace.{v} (n + 1)} {α : P ⟶ A}
    {α' : P' ⟶ A'} {rP : P ⟶ P'} {rA : A ⟶ A'} (h : α ≫ rA = rP ≫ α') (a : SimplexCategoryᵒᵖ) :
    (curryMap α).app a ≫ (curryMap rA).app a = (curryMap rP).app a ≫ (curryMap α').app a := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp, h]

end Squares

section Spans

variable {m : ℕ} {P A B C P' A' B' C' : NUpleSimplicialSpace.{v} (m + 1)} {α : P ⟶ A}
  {β : P ⟶ B} {γ : P ⟶ C} {α' : P' ⟶ A'} {β' : P' ⟶ B'} {γ' : P' ⟶ C'} (rP : P ⟶ P')
  {rA : A ⟶ A'} {rB : B ⟶ B'} {rC : C ⟶ C'}
  (hα : α ≫ rA = rP ≫ α') (hβ : β ≫ rB = rP ≫ β') (hγ : γ ≫ rC = rP ≫ γ')
  {T : Type*} {S : T → T → Type*} {fA : T → A.Obj} {fB : T → B.Obj} {fC : T → C.Obj}
  {gA : T → A'.Obj} {gB : T → B'.Obj} {gC : T → C'.Obj}
  {mA : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (fA τ) (fA τ')).Obj}
  {mB : ∀ {τ τ' : T}, S τ τ' → (B.homSpace (fB τ) (fB τ')).Obj}
  {mC : ∀ {τ τ' : T}, S τ τ' → (C.homSpace (fC τ) (fC τ')).Obj}
  {nA : ∀ {τ τ' : T}, S τ τ' → (A'.homSpace (gA τ) (gA τ')).Obj}
  {nB : ∀ {τ τ' : T}, S τ τ' → (B'.homSpace (gB τ) (gB τ')).Obj}
  {nC : ∀ {τ τ' : T}, S τ τ' → (C'.homSpace (gC τ) (gC τ')).Obj}
  (eA : ∀ τ, objMap rA (fA τ) = gA τ) (eB : ∀ τ, objMap rB (fB τ) = gB τ)
  (eC : ∀ τ, objMap rC (fC τ) = gC τ)
  (dA : ∀ {τ τ' : T} (s : S τ τ'), objMap (homSpaceMapOfEq rA (eA τ) (eA τ')) (mA s) = nA s)
  (dB : ∀ {τ τ' : T} (s : S τ τ'), objMap (homSpaceMapOfEq rB (eB τ) (eB τ')) (mB s) = nB s)
  (dC : ∀ {τ τ' : T} (s : S τ τ'), objMap (homSpaceMapOfEq rC (eC τ) (eC τ')) (mC s) = nC s)

include hα hβ hγ dA dB dC

/-- A natural span over labels goes along commuting maps to one over their named images. -/
theorem isNaturalSpan_objMap_named
    (h : IsNaturalSpan α β γ (fun τ => (fA τ, fB τ, fC τ))
      (fun s => (mA s, mB s, mC s))) :
    IsNaturalSpan α' β' γ' (fun τ => (gA τ, gB τ, gC τ))
      (fun s => (nA s, nB s, nC s)) :=
  isNaturalSpan_objMap rP rA rB rC hα hβ hγ (F := fun τ => (fA τ, fB τ, fC τ))
    (F' := fun τ => (gA τ, gB τ, gC τ))
    (Fm := fun s => (mA s, mB s, mC s)) (Fm' := fun s => (nA s, nB s, nC s))
    eA eB eC dA dB dC h

/-- Levelwise trivial fibrations reflect natural spans over named images. -/
theorem isNaturalSpan_of_objMap_named (tP : IsLevelTrivialFibration rP)
    (tA : IsLevelTrivialFibration rA) (tB : IsLevelTrivialFibration rB)
    (tC : IsLevelTrivialFibration rC)
    (h : IsNaturalSpan α' β' γ' (fun τ => (gA τ, gB τ, gC τ))
      (fun s => (nA s, nB s, nC s))) :
    IsNaturalSpan α β γ (fun τ => (fA τ, fB τ, fC τ)) (fun s => (mA s, mB s, mC s)) :=
  isNaturalSpan_of_objMap rP rA rB rC hα hβ hγ (F := fun τ => (fA τ, fB τ, fC τ))
    (F' := fun τ => (gA τ, gB τ, gC τ))
    (Fm := fun s => (mA s, mB s, mC s)) (Fm' := fun s => (nA s, nB s, nC s))
    eA eB eC dA dB dC tP tA tB tC h

end Spans

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (φ : A ⟶ A')
  (obj : S.Obj → (A.obj (1 : ℕ)).Obj)
  (one : ∀ {X Y : S.Obj}, S.One X Y →
    Obj (n := 2 + 1) ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)))
  (two : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D →
    Obj (n := 1 + 1) (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)))
  (three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
    S.Three M N → Obj (n := 0 + 1) ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C)
      (one D)).homSpace (two M) (two N)))
  (four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) → (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
      (two M) (two N)).homSpace (three f) (three g)).Obj)
  (obj' : S.Obj → (A'.obj (1 : ℕ)).Obj)
  (one' : ∀ {X Y : S.Obj}, S.One X Y →
    Obj (n := 2 + 1) ((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)))
  (two' : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D →
    Obj (n := 1 + 1) (((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)).homSpace (one' C) (one' D)))
  (three' : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
    Obj (n := 0 + 1) ((((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)).homSpace (one' C)
      (one' D)).homSpace (two' M) (two' N)))
  (four' : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) → (((((A'.obj (1 : ℕ)).homSpace (obj' X) (obj' Y)).homSpace (one' C)
      (one' D)).homSpace (two' M) (two' N)).homSpace (three' f) (three' g)).Obj)
  (hobj : ∀ X, objMap (φ.app (1 : ℕ)) (obj X) = obj' X)
  (hone : ∀ {X Y : S.Obj} (C : S.One X Y),
    objMap (m := 2 + 1) (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (one C) = one' C)
  (htwo : ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
    objMap (m := 1 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y))
      (hone C) (hone D)) (two M) = two' M)
  (hthree : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (f : S.Three M N),
    objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ))
      (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N)) (three f) = three' f)
  (hfour : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
    (η : f.1 ⟶ g.1), objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N))
      (hthree f) (hthree g)) (four η) = four' η)

include hfour

/-- Named images of labels that compose as in `BrTens` compose so. -/
theorem matchesComposition_objMap
    (h : MatchesComposition S (A.obj (1 : ℕ)) obj @one @two @three @four) :
    MatchesComposition S (A'.obj (1 : ℕ)) obj' @one' @two' @three' @four' := by
  have q₁ := fun (X Y : S.Obj) (C D : S.One X Y) => (BrTensModel.homSpaceMapOfEq_homSpaceArrow
    (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y Z
    obtain ⟨r, e₁, e₂, e₃, -⟩ := exists_compSpace_map (φ.app (1 : ℕ)) (hobj X) (hobj Y) (hobj Z)
    exact isNaturalSpan_objMap_named r e₁ e₂ e₃
      (T := Σ p : S.One X Y × S.One Y Z × S.One X Z,
        CentralAlg.Composite p.1.1 p.2.1.1 p.2.2.1)
      (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
        S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.HComposite s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
      (fun τ => hone τ.1.1) (fun τ => hone τ.1.2.1) (fun τ => hone τ.1.2.2)
      (fun s => htwo s.1.1) (fun s => htwo s.1.2.1) (fun s => htwo s.1.2.2) (h.1 X Y Z)
  · intro X Y Z C₁ D₁ C₂ D₂ CC DD cC cD
    obtain ⟨r, e₁, e₂, e₃, -⟩ := exists_compSpace_map (φ.app (1 : ℕ)) (hobj X) (hobj Y) (hobj Z)
    exact isNaturalSpan_objMap_named ((curryMap r).app (op ⦋1⦌)) (curryMap_app_comm e₁ _)
      (curryMap_app_comm e₂ _) (curryMap_app_comm e₃ _)
      (T := Σ p : S.Two C₁ D₁ × S.Two C₂ D₂ × S.Two CC DD,
        CenteredBimod.HComposite p.1.1 p.2.1.1 cC cD p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          CenteredBimod.IsHInducedFunctor τ.2 τ'.2 s.1.1 s.2.1.1 s.2.2.1})
      (fun τ => objMap_comm_named (q₁ X Y C₁ D₁) (htwo τ.1.1))
      (fun τ => objMap_comm_named (q₁ Y Z C₂ D₂) (htwo τ.1.2.1))
      (fun τ => objMap_comm_named (q₁ X Z CC DD) (htwo τ.1.2.2))
      (fun s => objMap_homSpaceMapOfEq_comm_named (q₁ X Y C₁ D₁) _ _ (hthree s.1.1))
      (fun s => objMap_homSpaceMapOfEq_comm_named (q₁ Y Z C₂ D₂) _ _ (hthree s.1.2.1))
      (fun s => objMap_homSpaceMapOfEq_comm_named (q₁ X Z CC DD) _ _ (hthree s.1.2.2))

      (h.2.1 cC cD)
  · intro X Y Z C₁ D₁ C₂ D₂ CC DD cC cD M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃ k₁ k₂ k₃ hd
    obtain ⟨r, e₁, e₂, e₃, -⟩ := exists_compSpace_map (φ.app (1 : ℕ)) (hobj X) (hobj Y) (hobj Z)
    have s₁ := BrTensModel.arrowsOver_comp_curryMap (q₁ X Y C₁ D₁) (htwo M) (htwo M')
    have s₂ := BrTensModel.arrowsOver_comp_curryMap (q₁ Y Z C₂ D₂) (htwo N) (htwo N')
    have s₃ := BrTensModel.arrowsOver_comp_curryMap (q₁ X Z CC DD) (htwo Q) (htwo Q')
    exact isNaturalSpan_objMap_named ((curryMap ((curryMap r).app (op ⦋1⦌))).app (op ⦋1⦌))
      (curryMap_app_comm (curryMap_app_comm e₁ _) _) (curryMap_app_comm (curryMap_app_comm e₂ _) _)
      (curryMap_app_comm (curryMap_app_comm e₃ _) _) (T := J) (S := fun i j => i ⟶ j)
      (fun j => objMap_comm_named s₁ (hthree ⟨Φ₁.obj j, k₁ j⟩))
      (fun j => objMap_comm_named s₂ (hthree ⟨Φ₂.obj j, k₂ j⟩))
      (fun j => objMap_comm_named s₃ (hthree ⟨Φ₃.obj j, k₃ j⟩))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₁ _ _
        (hfour (f := ⟨Φ₁.obj i, k₁ i⟩) (g := ⟨Φ₁.obj j, k₁ j⟩) (Φ₁.map s)))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₂ _ _
        (hfour (f := ⟨Φ₂.obj i, k₂ i⟩) (g := ⟨Φ₂.obj j, k₂ j⟩) (Φ₂.map s)))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₃ _ _
        (hfour (f := ⟨Φ₃.obj i, k₃ i⟩) (g := ⟨Φ₃.obj j, k₃ j⟩) (Φ₃.map s)))
      (h.2.2.1 k₁ k₂ k₃ hd)
  · intro X Y C D E
    obtain ⟨r, e₁, e₂, e₃, -⟩ := exists_compSpace_map
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D) (hone E)
    exact isNaturalSpan_objMap_named r e₁ e₂ e₃
      (T := Σ p : S.Two C D × S.Two D E × S.Two C E,
        CenteredBimod.Composite p.1.1 p.2.1.1 p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          BimodCatB.IsInducedFunctor τ.2.toComposite τ'.2.toComposite s.1.1.toHom
            s.2.1.1.toHom s.2.2.1.toHom})
      (fun τ => htwo τ.1.1) (fun τ => htwo τ.1.2.1) (fun τ => htwo τ.1.2.2)
      (fun s => hthree s.1.1) (fun s => hthree s.1.2.1) (fun s => hthree s.1.2.2)
      (h.2.2.2.1 C D E)
  · intro X Y C D E M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃ k₁ k₂ k₃ hd
    obtain ⟨r, e₁, e₂, e₃, -⟩ := exists_compSpace_map
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D) (hone E)
    have s₁ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D))
      (htwo M) (htwo M')).symm
    have s₂ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone D) (hone E))
      (htwo N) (htwo N')).symm
    have s₃ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone E))
      (htwo Q) (htwo Q')).symm
    exact isNaturalSpan_objMap_named ((curryMap r).app (op ⦋1⦌)) (curryMap_app_comm e₁ _)
      (curryMap_app_comm e₂ _) (curryMap_app_comm e₃ _) (T := J) (S := fun i j => i ⟶ j)
      (fun j => objMap_comm_named s₁ (hthree ⟨Φ₁.obj j, k₁ j⟩))
      (fun j => objMap_comm_named s₂ (hthree ⟨Φ₂.obj j, k₂ j⟩))
      (fun j => objMap_comm_named s₃ (hthree ⟨Φ₃.obj j, k₃ j⟩))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₁ _ _
        (hfour (f := ⟨Φ₁.obj i, k₁ i⟩) (g := ⟨Φ₁.obj j, k₁ j⟩) (Φ₁.map s)))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₂ _ _
        (hfour (f := ⟨Φ₂.obj i, k₂ i⟩) (g := ⟨Φ₂.obj j, k₂ j⟩) (Φ₂.map s)))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₃ _ _
        (hfour (f := ⟨Φ₃.obj i, k₃ i⟩) (g := ⟨Φ₃.obj j, k₃ j⟩) (Φ₃.map s)))
      (h.2.2.2.2.1 k₁ k₂ k₃ hd)
  · intro X Y C D M N Q
    obtain ⟨r, e₁, e₂, e₃, -⟩ := exists_compSpace_map
      (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D))
      (htwo M) (htwo N) (htwo Q)
    exact isNaturalSpan_objMap_named r e₁ e₂ e₃
      (T := S.Three M N × S.Three N Q) (S := fun p q => (p.1.1 ⟶ q.1.1) × (p.2.1 ⟶ q.2.1))
      (fun p => hthree p.1) (fun p => hthree p.2) (fun _ => hthree _)
      (fun s => hfour s.1) (fun s => hfour s.2) (fun _ => hfour _)
      (h.2.2.2.2.2.1 M N Q)
  · intro X Y C D M N f g f' η θ
    rw [← hfour η, ← hfour θ, ← hfour (η ≫ θ)]
    exact isCompositeArrow_objMapOfEq _ _ _ _ (h.2.2.2.2.2.2.1 η θ)
  · intro X
    rw [← hone, ← objMap_homSpaceMapOfEq_idHom (φ.app (1 : ℕ)) (hobj X)]
    exact isEquivalentObj_objMap _ (h.2.2.2.2.2.2.2.1 X)
  · intro X Y C
    rw [← htwo, ← objMap_homSpaceMapOfEq_idHom
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C)]
    exact isEquivalentObj_objMap _ (h.2.2.2.2.2.2.2.2.1 C)
  · intro X Y C D M
    rw [← hthree, ← objMap_homSpaceMapOfEq_idHom (homSpaceMapOfEq
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M)]
    exact isEquivalentObj_objMap _ (h.2.2.2.2.2.2.2.2.2.1 M)
  · intro X Y C D M N f
    rw [← hfour, ← objMap_homSpaceMapOfEq_idHom (homSpaceMapOfEq (homSpaceMapOfEq
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)) (htwo M) (htwo N))
      (hthree f)]
    exact isEquivalentObj_objMap _ (h.2.2.2.2.2.2.2.2.2.2 f)

/-- A levelwise trivial fibration reflects that labels compose as in `BrTens`. -/
theorem matchesComposition_of_objMap (hr : IsLevelTrivialFibration (φ.app (1 : ℕ)))
    (h : MatchesComposition S (A'.obj (1 : ℕ)) obj' @one' @two' @three' @four') :
    MatchesComposition S (A.obj (1 : ℕ)) obj @one @two @three @four := by
  have q₁ := fun (X Y : S.Obj) (C D : S.One X Y) => (BrTensModel.homSpaceMapOfEq_homSpaceArrow
    (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D)).symm
  have t₁ := fun X Y : S.Obj => hr.homSpaceMapOfEq (hobj X) (hobj Y)
  have t₂ := fun (X Y : S.Obj) (C D : S.One X Y) =>
    (t₁ X Y).homSpaceMapOfEq (hone C) (hone D)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y Z
    obtain ⟨r, e₁, e₂, e₃, er⟩ := exists_compSpace_map (φ.app (1 : ℕ)) (hobj X) (hobj Y) (hobj Z)
    exact isNaturalSpan_of_objMap_named r e₁ e₂ e₃
      (T := Σ p : S.One X Y × S.One Y Z × S.One X Z,
        CentralAlg.Composite p.1.1 p.2.1.1 p.2.2.1)
      (S := fun τ τ' => Σ s : S.Two τ.1.1 τ'.1.1 × S.Two τ.1.2.1 τ'.1.2.1 ×
        S.Two τ.1.2.2 τ'.1.2.2, CenteredBimod.HComposite s.1.1 s.2.1.1 τ.2 τ'.2 s.2.2.1)
      (fun τ => hone τ.1.1) (fun τ => hone τ.1.2.1) (fun τ => hone τ.1.2.2)
      (fun s => htwo s.1.1) (fun s => htwo s.1.2.1) (fun s => htwo s.1.2.2) (er hr) (t₁ X Y)
      (t₁ Y Z) (t₁ X Z) (h.1 X Y Z)
  · intro X Y Z C₁ D₁ C₂ D₂ CC DD cC cD
    obtain ⟨r, e₁, e₂, e₃, er⟩ := exists_compSpace_map (φ.app (1 : ℕ)) (hobj X) (hobj Y) (hobj Z)
    exact isNaturalSpan_of_objMap_named ((curryMap r).app (op ⦋1⦌)) (curryMap_app_comm e₁ _)
      (curryMap_app_comm e₂ _) (curryMap_app_comm e₃ _)
      (T := Σ p : S.Two C₁ D₁ × S.Two C₂ D₂ × S.Two CC DD,
        CenteredBimod.HComposite p.1.1 p.2.1.1 cC cD p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          CenteredBimod.IsHInducedFunctor τ.2 τ'.2 s.1.1 s.2.1.1 s.2.2.1})
      (fun τ => objMap_comm_named (q₁ X Y C₁ D₁) (htwo τ.1.1))
      (fun τ => objMap_comm_named (q₁ Y Z C₂ D₂) (htwo τ.1.2.1))
      (fun τ => objMap_comm_named (q₁ X Z CC DD) (htwo τ.1.2.2))
      (fun s => objMap_homSpaceMapOfEq_comm_named (q₁ X Y C₁ D₁) _ _ (hthree s.1.1))
      (fun s => objMap_homSpaceMapOfEq_comm_named (q₁ Y Z C₂ D₂) _ _ (hthree s.1.2.1))
      (fun s => objMap_homSpaceMapOfEq_comm_named (q₁ X Z CC DD) _ _ (hthree s.1.2.2))
      ((er hr).curryMap_app _) ((t₁ X Y).curryMap_app _) ((t₁ Y Z).curryMap_app _)
      ((t₁ X Z).curryMap_app _)
      (h.2.1 cC cD)
  · intro X Y Z C₁ D₁ C₂ D₂ CC DD cC cD M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃ k₁ k₂ k₃ hd
    obtain ⟨r, e₁, e₂, e₃, er⟩ := exists_compSpace_map (φ.app (1 : ℕ)) (hobj X) (hobj Y) (hobj Z)
    have s₁ := BrTensModel.arrowsOver_comp_curryMap (q₁ X Y C₁ D₁) (htwo M) (htwo M')
    have s₂ := BrTensModel.arrowsOver_comp_curryMap (q₁ Y Z C₂ D₂) (htwo N) (htwo N')
    have s₃ := BrTensModel.arrowsOver_comp_curryMap (q₁ X Z CC DD) (htwo Q) (htwo Q')
    exact isNaturalSpan_of_objMap_named ((curryMap ((curryMap r).app (op ⦋1⦌))).app (op ⦋1⦌))
      (curryMap_app_comm (curryMap_app_comm e₁ _) _) (curryMap_app_comm (curryMap_app_comm e₂ _) _)
      (curryMap_app_comm (curryMap_app_comm e₃ _) _) (T := J) (S := fun i j => i ⟶ j)
      (fun j => objMap_comm_named s₁ (hthree ⟨Φ₁.obj j, k₁ j⟩))
      (fun j => objMap_comm_named s₂ (hthree ⟨Φ₂.obj j, k₂ j⟩))
      (fun j => objMap_comm_named s₃ (hthree ⟨Φ₃.obj j, k₃ j⟩))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₁ _ _
        (hfour (f := ⟨Φ₁.obj i, k₁ i⟩) (g := ⟨Φ₁.obj j, k₁ j⟩) (Φ₁.map s)))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₂ _ _
        (hfour (f := ⟨Φ₂.obj i, k₂ i⟩) (g := ⟨Φ₂.obj j, k₂ j⟩) (Φ₂.map s)))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₃ _ _
        (hfour (f := ⟨Φ₃.obj i, k₃ i⟩) (g := ⟨Φ₃.obj j, k₃ j⟩) (Φ₃.map s)))
      (((er hr).curryMap_app _).curryMap_app _) (((t₁ X Y).curryMap_app _).curryMap_app _)
      (((t₁ Y Z).curryMap_app _).curryMap_app _) (((t₁ X Z).curryMap_app _).curryMap_app _)
      (h.2.2.1 k₁ k₂ k₃ hd)
  · intro X Y C D E
    obtain ⟨r, e₁, e₂, e₃, er⟩ := exists_compSpace_map
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D) (hone E)
    exact isNaturalSpan_of_objMap_named r e₁ e₂ e₃
      (T := Σ p : S.Two C D × S.Two D E × S.Two C E,
        CenteredBimod.Composite p.1.1 p.2.1.1 p.2.2.1)
      (S := fun τ τ' => {s : S.Three τ.1.1 τ'.1.1 × S.Three τ.1.2.1 τ'.1.2.1 ×
        S.Three τ.1.2.2 τ'.1.2.2 //
          BimodCatB.IsInducedFunctor τ.2.toComposite τ'.2.toComposite s.1.1.toHom
            s.2.1.1.toHom s.2.2.1.toHom})
      (fun τ => htwo τ.1.1) (fun τ => htwo τ.1.2.1) (fun τ => htwo τ.1.2.2)
      (fun s => hthree s.1.1) (fun s => hthree s.1.2.1) (fun s => hthree s.1.2.2) (er (t₁ X Y))
      (t₂ X Y C D) (t₂ X Y D E) (t₂ X Y C E) (h.2.2.2.1 C D E)
  · intro X Y C D E M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃ k₁ k₂ k₃ hd
    obtain ⟨r, e₁, e₂, e₃, er⟩ := exists_compSpace_map
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D) (hone E)
    have s₁ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D))
      (htwo M) (htwo M')).symm
    have s₂ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone D) (hone E))
      (htwo N) (htwo N')).symm
    have s₃ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone E))
      (htwo Q) (htwo Q')).symm
    exact isNaturalSpan_of_objMap_named ((curryMap r).app (op ⦋1⦌)) (curryMap_app_comm e₁ _)
      (curryMap_app_comm e₂ _) (curryMap_app_comm e₃ _) (T := J) (S := fun i j => i ⟶ j)
      (fun j => objMap_comm_named s₁ (hthree ⟨Φ₁.obj j, k₁ j⟩))
      (fun j => objMap_comm_named s₂ (hthree ⟨Φ₂.obj j, k₂ j⟩))
      (fun j => objMap_comm_named s₃ (hthree ⟨Φ₃.obj j, k₃ j⟩))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₁ _ _
        (hfour (f := ⟨Φ₁.obj i, k₁ i⟩) (g := ⟨Φ₁.obj j, k₁ j⟩) (Φ₁.map s)))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₂ _ _
        (hfour (f := ⟨Φ₂.obj i, k₂ i⟩) (g := ⟨Φ₂.obj j, k₂ j⟩) (Φ₂.map s)))
      (fun {i j} s => objMap_homSpaceMapOfEq_comm_named s₃ _ _
        (hfour (f := ⟨Φ₃.obj i, k₃ i⟩) (g := ⟨Φ₃.obj j, k₃ j⟩) (Φ₃.map s)))
      ((er (t₁ X Y)).curryMap_app _) ((t₂ X Y C D).curryMap_app _)
      ((t₂ X Y D E).curryMap_app _) ((t₂ X Y C E).curryMap_app _) (h.2.2.2.2.1 k₁ k₂ k₃ hd)
  · intro X Y C D M N Q
    obtain ⟨r, e₁, e₂, e₃, er⟩ := exists_compSpace_map
      (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj X) (hobj Y)) (hone C) (hone D))
      (htwo M) (htwo N) (htwo Q)
    exact isNaturalSpan_of_objMap_named r e₁ e₂ e₃
      (T := S.Three M N × S.Three N Q) (S := fun p q => (p.1.1 ⟶ q.1.1) × (p.2.1 ⟶ q.2.1))
      (fun p => hthree p.1) (fun p => hthree p.2) (fun _ => hthree _)
      (fun s => hfour s.1) (fun s => hfour s.2) (fun _ => hfour _) (er (t₂ X Y C D))
      ((t₂ X Y C D).homSpaceMapOfEq _ _) ((t₂ X Y C D).homSpaceMapOfEq _ _)
      ((t₂ X Y C D).homSpaceMapOfEq _ _) (h.2.2.2.2.2.1 M N Q)
  · intro X Y C D M N f g f' η θ
    refine isCompositeArrow_of_mapOfEq ((t₂ X Y C D).homSpaceMapOfEq (htwo M) (htwo N))
      (hthree f) (hthree g) (hthree f') ?_
    rw [hfour, hfour, hfour]
    exact h.2.2.2.2.2.2.1 η θ
  · intro X
    exact ((t₁ X X).isEquivalentObj_iff (hone _) (objMap_homSpaceMapOfEq_idHom _ _)).1
      (h.2.2.2.2.2.2.2.1 X)
  · intro X Y C
    exact ((t₂ X Y C C).isEquivalentObj_iff (htwo _) (objMap_homSpaceMapOfEq_idHom _ _)).1
      (h.2.2.2.2.2.2.2.2.1 C)
  · intro X Y C D M
    exact (((t₂ X Y C D).homSpaceMapOfEq (htwo M) (htwo M)).isEquivalentObj_iff (hthree _)
      (objMap_homSpaceMapOfEq_idHom _ _)).1 (h.2.2.2.2.2.2.2.2.2.1 M)
  · intro X Y C D M N f
    exact ((((t₂ X Y C D).homSpaceMapOfEq (htwo M) (htwo N)).homSpaceMapOfEq (hthree f)
      (hthree f)).isEquivalentObj_iff (hfour _) (objMap_homSpaceMapOfEq_idHom _ _)).1
      (h.2.2.2.2.2.2.2.2.2.2 f)

end BraidedDualizability.Transport
