import Canon.PrTensor.Presentation.Proofs.Transport.BrTensComposition

/-!
# Presentations of the Morita 3-category along maps

The clauses of a presentation as the Morita 3-category of tensor categories go along maps of
functors out of `Γ` to named images of the labels, and levelwise trivial fibrations reflect them.

The levels of spaces of arrows are spelled `n + 1` (`Obj (n := 1 + 1)` rather than at `2`) where
their objects bound further spaces of arrows: a mixture makes definitional checks unfold them.

## Main results

* `matchesComposition_objMap`, `matchesProduct_objMap`: named images.
* `matchesComposition_of_objMap`, `matchesProduct_of_objMap`: reflection.
-/

universe u v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Bicategory
open TensorCat (IsCompositeArrow IsUnitObj)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

noncomputable section

namespace BraidedDualizability.Transport.TensPresentation

open _root_.PrTensor _root_.PrTensor.TensPresentation

variable {k : Type u} [Field k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (φ : A ⟶ A')

section Clauses

variable (obj : TensCat k → (A.obj (1 : ℕ)).Obj)
  (one : ∀ {C D : TensCat k},
    BimodCatB C D → Obj (n := 1 + 1) ((A.obj (1 : ℕ)).homSpace (obj C) (obj D)))
  (two : ∀ {C D : TensCat k} {M N : BimodCatB C D},
    (M ⟶ N) → Obj (n := 0 + 1)
      (((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)))
  (three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
    (f ⟶ g) → ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
      (two f) (two g)).Obj)
  (obj' : TensCat k → (A'.obj (1 : ℕ)).Obj)
  (one' : ∀ {C D : TensCat k}, BimodCatB C D →
    Obj (n := 1 + 1) ((A'.obj (1 : ℕ)).homSpace (obj' C) (obj' D)))
  (two' : ∀ {C D : TensCat k} {M N : BimodCatB C D},
    (M ⟶ N) → Obj (n := 0 + 1)
      (((A'.obj (1 : ℕ)).homSpace (obj' C) (obj' D)).homSpace (one' M) (one' N)))
  (three' : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
    (f ⟶ g) → ((((A'.obj (1 : ℕ)).homSpace (obj' C) (obj' D)).homSpace (one' M) (one' N)).homSpace
      (two' f) (two' g)).Obj)
  (hobj : ∀ C, objMap (φ.app (1 : ℕ)) (obj C) = obj' C)
  (hone : ∀ {C D : TensCat k} (M : BimodCatB C D),
    objMap (m := 1 + 1) (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D)) (one M) = one' M)
  (htwo : ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N),
    objMap (m := 0 + 1) (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D))
      (hone M) (hone N)) (two f) = two' f)
  (hthree : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η : f ⟶ g),
    objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D))
      (hone M) (hone N)) (htwo f) (htwo g)) (three η) = three' η)

include hthree

/-- Named images of labels that label identities do so. -/
theorem labelsIdentities_objMap (h : LabelsIdentities obj @one @two @three) :
    LabelsIdentities obj' @one' @two' @three' := by
  refine ⟨fun C => ?_, fun {C D} M => ?_, fun {C D M N} f => ?_⟩
  · rw [← hone, ← objMap_homSpaceMapOfEq_idHom (φ.app (1 : ℕ)) (hobj C)]
    exact isEquivalentObj_objMap _ (h.1 C)
  · rw [← htwo, ← objMap_homSpaceMapOfEq_idHom
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D)) (hone M)]
    exact isEquivalentObj_objMap _ (h.2.1 M)
  · rw [← hthree, ← objMap_homSpaceMapOfEq_idHom (homSpaceMapOfEq
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D)) (hone M) (hone N)) (htwo f)]
    exact isEquivalentObj_objMap _ (h.2.2 f)

/-- A levelwise trivial fibration reflects labelling of identities. -/
theorem labelsIdentities_of_objMap (hr : IsLevelTrivialFibration (φ.app (1 : ℕ)))
    (h : LabelsIdentities obj' @one' @two' @three') :
    LabelsIdentities obj @one @two @three :=
  have t₁ := fun C D : TensCat k => hr.homSpaceMapOfEq (hobj C) (hobj D)
  ⟨fun C => ((t₁ C C).isEquivalentObj_iff (hone _) (objMap_homSpaceMapOfEq_idHom _ _)).1 (h.1 C),
    fun {C D} M => (((t₁ C D).homSpaceMapOfEq (hone M) (hone M)).isEquivalentObj_iff (htwo _)
      (objMap_homSpaceMapOfEq_idHom _ _)).1 (h.2.1 M),
    fun {C D M N} f => ((((t₁ C D).homSpaceMapOfEq (hone M) (hone N)).homSpaceMapOfEq (htwo f)
      (htwo f)).isEquivalentObj_iff (hthree _) (objMap_homSpaceMapOfEq_idHom _ _)).1 (h.2.2 f)⟩

/-- Named images of labels that compose as in the Morita 3-category do so. -/
theorem matchesComposition_objMap (hW' : IsCompleteNFoldSegal (A'.obj (1 : ℕ)))
    (h : MatchesComposition obj @one @two @three) :
    MatchesComposition obj' @one' @two' @three' := by
  refine ⟨hW', fun C D E => ?_, fun {C D} M N Q => ?_, fun {C D M N f g f'} η θ => ?_⟩
  · obtain ⟨t, u, hs, hc, hi, hJ⟩ := h.2.1 C D E
    obtain ⟨r, e₁, e₂, e₃, -⟩ := exists_compSpace_map (φ.app (1 : ℕ)) (hobj C) (hobj D) (hobj E)
    refine ⟨fun τ => objMap r (t τ), fun {τ τ'} s => objMap (homSpaceMap r (t τ) (t τ')) (u s),
      ?_, fun s s' s'' e => isCompositeArrow_objMap r (hc s s' s'' e), fun {τ} s e =>
        objMap_homSpaceMap_idHom r (t τ) ▸
          isEquivalentObj_objMap (homSpaceMap r (t τ) (t τ)) (hi s e), fun τ τ' => ?_⟩
    · exact isSpanFamily_objMap r _ _ _ e₁ e₂ e₃
        (T := PresentedComposite C D E) (S := fun τ τ' => InducedTriple τ τ')
        (F := fun τ => (one τ.1.1, one τ.1.2.1, one τ.1.2.2))
        (Fm := fun s => (two s.1.1, two s.1.2.1, two s.1.2.2))
        (F' := fun τ => (one' τ.1.1, one' τ.1.2.1, one' τ.1.2.2))
        (Fm' := fun s => (two' s.1.1, two' s.1.2.1, two' s.1.2.2))
        (fun τ => hone τ.1.1) (fun τ => hone τ.1.2.1) (fun τ => hone τ.1.2.2)
        (fun s => htwo s.1.1) (fun s => htwo s.1.2.1) (fun s => htwo s.1.2.2) hs
    intro J _ Φ₁ Φ₂ Φ₃ hΦ v
    have q₁ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D)) (hone τ.1.1) (hone τ'.1.1)).symm
    have q₂ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj D) (hobj E)) (hone τ.1.2.1) (hone τ'.1.2.1)).symm
    have q₃ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj E)) (hone τ.1.2.2) (hone τ'.1.2.2)).symm
    exact exists_functorialSpanFamily_objMap (homSpaceMap r (t τ) (t τ'))
      (BrTensModel.arrowsOver_comp_curryMap (x := t τ) (y := t τ') e₁ rfl rfl)
      (BrTensModel.arrowsOver_comp_curryMap (x := t τ) (y := t τ') e₂ rfl rfl)
      (BrTensModel.arrowsOver_comp_curryMap (x := t τ) (y := t τ') e₃ rfl rfl)
      (fun i => objMap_comm_named q₁ (htwo (Φ₁.obj i)))
      (fun i => objMap_comm_named q₂ (htwo (Φ₂.obj i)))
      (fun i => objMap_comm_named q₃ (htwo (Φ₃.obj i)))
      (fun s => objMap_homSpaceMapOfEq_comm_named q₁ _ _ (hthree (Φ₁.map s)))
      (fun s => objMap_homSpaceMapOfEq_comm_named q₂ _ _ (hthree (Φ₂.map s)))
      (fun s => objMap_homSpaceMapOfEq_comm_named q₃ _ _ (hthree (Φ₃.map s))) (hJ τ τ' hΦ)
  · obtain ⟨t, h₂⟩ := h.2.2.1 M N Q
    obtain ⟨r, e₁, e₂, e₃, -⟩ := exists_compSpace_map
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D)) (hone M) (hone N) (hone Q)
    refine ⟨fun p => objMap r (t p), ?_⟩
    have key := exists_functorialSpanFamily_objMap r e₁ e₂ e₃ (J := (M ⟶ N) × (N ⟶ Q))
      (fun p => htwo p.1) (fun p => htwo p.2) (fun p => htwo (p.1 ≫ p.2))
      (fun s => hthree (Prod.fst s)) (fun s => hthree (Prod.snd s))
      (fun {p q} s => hthree ((Prod.fst s ▷ p.2) ≫ (q.1 ◁ Prod.snd s))) (t := t)
    with_reducible exact key h₂
  · rw [← hthree η, ← hthree θ, ← hthree (η ≫ θ)]
    have h₃ := isCompositeArrow_objMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (φ.app (1 : ℕ))
      (hobj C) (hobj D)) (hone M) (hone N)) (htwo f) (htwo g) (htwo f') (h.2.2.2 η θ)
    with_reducible exact h₃

/-- A levelwise trivial fibration reflects composition as in the Morita 3-category. -/
theorem matchesComposition_of_objMap (hr : IsLevelTrivialFibration (φ.app (1 : ℕ)))
    (hW : IsCompleteNFoldSegal (A.obj (1 : ℕ)))
    (h : MatchesComposition obj' @one' @two' @three') :
    MatchesComposition obj @one @two @three := by
  have t₁ := fun C D : TensCat k => hr.homSpaceMapOfEq (hobj C) (hobj D)
  have t₂ := fun (C D : TensCat k) (M N : BimodCatB C D) =>
    (t₁ C D).homSpaceMapOfEq (hone M) (hone N)
  refine ⟨hW, fun C D E => ?_, fun {C D} M N Q => ?_, fun {C D M N f g f'} η θ => ?_⟩
  · obtain ⟨t', u', hs, hc, hi, hJ⟩ := h.2.1 C D E
    obtain ⟨r, e₁, e₂, e₃, er⟩ := exists_compSpace_map (φ.app (1 : ℕ)) (hobj C) (hobj D) (hobj E)
    have tR := er hr
    choose t ht using fun τ => tR.exists_objMap_eq (t' τ)
    obtain rfl : t' = fun τ => objMap r (t τ) := funext fun τ => (ht τ).symm
    choose u hu using fun (τ τ' : PresentedComposite C D E) (s : InducedTriple τ τ') =>
      (tR.homSpaceMap (t τ) (t τ')).exists_objMap_eq (u' s)
    obtain rfl : @u' = fun τ τ' s => objMap (homSpaceMap r (t τ) (t τ')) (u τ τ' s) :=
      funext fun τ => funext fun τ' => funext fun s => (hu τ τ' s).symm
    refine ⟨t, fun {τ τ'} s => u τ τ' s, ?_,
      fun s s' s'' e => tR.isCompositeArrow_of_map (hc s s' s'' e),
      fun {τ} s e => ((tR.homSpaceMap (t τ) (t τ)).isEquivalentObj_iff rfl
        (objMap_homSpaceMap_idHom r (t τ))).1 (hi s e), fun τ τ' => ?_⟩
    · exact isSpanFamily_of_objMap r _ _ _ e₁ e₂ e₃
        (T := PresentedComposite C D E) (S := fun τ τ' => InducedTriple τ τ')
        (F := fun τ => (one τ.1.1, one τ.1.2.1, one τ.1.2.2))
        (Fm := fun s => (two s.1.1, two s.1.2.1, two s.1.2.2))
        (F' := fun τ => (one' τ.1.1, one' τ.1.2.1, one' τ.1.2.2))
        (Fm' := fun s => (two' s.1.1, two' s.1.2.1, two' s.1.2.2))
        (fun τ => hone τ.1.1) (fun τ => hone τ.1.2.1) (fun τ => hone τ.1.2.2)
        (fun s => htwo s.1.1) (fun s => htwo s.1.2.1) (fun s => htwo s.1.2.2)
        (t₁ C D) (t₁ D E) (t₁ C E) hs
    intro J _ Φ₁ Φ₂ Φ₃ hΦ v
    have q₁ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D)) (hone τ.1.1) (hone τ'.1.1)).symm
    have q₂ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj D) (hobj E)) (hone τ.1.2.1) (hone τ'.1.2.1)).symm
    have q₃ := (BrTensModel.homSpaceMapOfEq_homSpaceArrow
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj E)) (hone τ.1.2.2) (hone τ'.1.2.2)).symm
    exact exists_functorialSpanFamily_of_objMap (homSpaceMap r (t τ) (t τ'))
      (BrTensModel.arrowsOver_comp_curryMap (x := t τ) (y := t τ') e₁ rfl rfl)
      (BrTensModel.arrowsOver_comp_curryMap (x := t τ) (y := t τ') e₂ rfl rfl)
      (BrTensModel.arrowsOver_comp_curryMap (x := t τ) (y := t τ') e₃ rfl rfl)
      (fun i => objMap_comm_named q₁ (htwo (Φ₁.obj i)))
      (fun i => objMap_comm_named q₂ (htwo (Φ₂.obj i)))
      (fun i => objMap_comm_named q₃ (htwo (Φ₃.obj i)))
      (fun s => objMap_homSpaceMapOfEq_comm_named q₁ _ _ (hthree (Φ₁.map s)))
      (fun s => objMap_homSpaceMapOfEq_comm_named q₂ _ _ (hthree (Φ₂.map s)))
      (fun s => objMap_homSpaceMapOfEq_comm_named q₃ _ _ (hthree (Φ₃.map s)))
      (tR.homSpaceMap _ _) ((t₁ C D).curryMap_app _) ((t₁ D E).curryMap_app _)
      ((t₁ C E).curryMap_app _) (hJ τ τ' hΦ)
  · obtain ⟨t', h₂⟩ := h.2.2.1 M N Q
    obtain ⟨r, e₁, e₂, e₃, er⟩ := exists_compSpace_map
      (homSpaceMapOfEq (φ.app (1 : ℕ)) (hobj C) (hobj D)) (hone M) (hone N) (hone Q)
    have tR := er (t₁ C D)
    choose t ht using fun p => tR.exists_objMap_eq (t' p)
    obtain rfl : t' = fun p => objMap r (t p) := funext fun p => (ht p).symm
    refine ⟨t, ?_⟩
    have key := exists_functorialSpanFamily_of_objMap r e₁ e₂ e₃ (J := (M ⟶ N) × (N ⟶ Q))
      (fun p => htwo p.1) (fun p => htwo p.2) (fun p => htwo (p.1 ≫ p.2))
      (fun s => hthree (Prod.fst s)) (fun s => hthree (Prod.snd s))
      (fun {p q} s => hthree ((Prod.fst s ▷ p.2) ≫ (q.1 ◁ Prod.snd s))) (t := t) tR
      (t₂ C D M N) (t₂ C D N Q) (t₂ C D M Q)
    with_reducible exact key h₂
  · refine isCompositeArrow_of_mapOfEq (t₂ C D M N) (htwo f) (htwo g) (htwo f') ?_
    rw [hthree, hthree, hthree]
    exact h.2.2.2 η θ

/-- Named images of labels whose product is the Deligne–Kelly product have this product. -/
theorem matchesProduct_objMap (hA' : IsSymmetricMonoidal A')
    (h : MatchesProduct A obj @one @two @three) :
    MatchesProduct A' obj' @one' @two' @three' := by
  have q₁ := fun C D : TensCat k =>
    (BrTensModel.homSpaceMapOfEq_homSpaceArrow (φ.app (1 : ℕ)) (hobj C) (hobj D)).symm
  have q₂ := fun (C D : TensCat k) (M N : BimodCatB C D) =>
    BrTensModel.arrowsOver_comp_curryMap (q₁ C D) (hone M) (hone N)
  refine ⟨isSymmetricTensorFamily_objMap φ (fun τ => hobj τ.1.1) (fun τ => hobj τ.1.2.1)
      (fun τ => hobj τ.1.2.2) (fun s => hone s.1.1) (fun s => hone s.1.2.1) (fun s => hone s.1.2.2)
      (fun _ => objMap_homSpaceMapOfEq_idHom _ _) (fun _ => objMap_homSpaceMapOfEq_idHom _ _)
      (fun _ => objMap_homSpaceMapOfEq_idHom _ _) hA' h.1, ?_, ?_⟩
  · intro C₁ C₂ C D₁ D₂ D TC TD
    exact isSymmetricTensorFamily_objMap_named (Functor.whiskerRight φ (arrowsFunctor 2))
      (q₁ C₁ D₁) (q₁ C₂ D₂) (q₁ C D)
      (T := Σ p : BimodCatB C₁ D₁ × BimodCatB C₂ D₂ × BimodCatB C D,
        BimodCatB.ExternalProduct p.1 p.2.1 TC TD p.2.2)
      (S := fun τ τ' => {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) ×
        (τ.1.2.2 ⟶ τ'.1.2.2) // BimodCatB.IsProductFunctor τ.2 τ'.2 s.1 s.2.1 s.2.2})
      (fun τ => hone τ.1.1) (fun τ => hone τ.1.2.1) (fun τ => hone τ.1.2.2)
      (fun s => htwo s.1.1) (fun s => htwo s.1.2.1) (fun s => htwo s.1.2.2)
      hA'.comp_arrowsFunctor (h.2.1 TC TD)
  · intro C₁ C₂ C D₁ D₂ D M M' N N' TC TD Q Q' E E'
    exact isSymmetricTensorFamily_objMap_named
      (Functor.whiskerRight φ (arrowsFunctor 2 ⋙ arrowsFunctor 1))
      (q₂ C₁ D₁ M M') (q₂ C₂ D₂ N N') (q₂ C D Q Q')
      (T := Σ p : (M ⟶ M') × (N ⟶ N') × (Q ⟶ Q'),
        {e : BimodCatB.ProductComparison E E' p.1 p.2.1 p.2.2 //
          BimodCatB.IsProductVia E E' p.1 p.2.1 p.2.2 e})
      (S := fun τ τ' => {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) ×
        (τ.1.2.2 ⟶ τ'.1.2.2) //
          BimodCatB.IsProductTransformation E E' τ.2.1 τ'.2.1 s.1 s.2.1 s.2.2})
      (fun τ => htwo τ.1.1) (fun τ => htwo τ.1.2.1) (fun τ => htwo τ.1.2.2)
      (fun s => hthree s.1.1) (fun s => hthree s.1.2.1) (fun s => hthree s.1.2.2)
      hA'.comp_arrowsFunctor.comp_arrowsFunctor (h.2.2 E E')

/-- A levelwise trivial fibration reflects that the product is the Deligne–Kelly product. -/
theorem matchesProduct_of_objMap (hφ : ∀ m, IsLevelTrivialFibration (φ.app m))
    (hA : IsSymmetricMonoidalComplete A) (hA' : IsSymmetricMonoidalComplete A')
    (h : MatchesProduct A' obj' @one' @two' @three') :
    MatchesProduct A obj @one @two @three := by
  have q₁ := fun C D : TensCat k =>
    (BrTensModel.homSpaceMapOfEq_homSpaceArrow (φ.app (1 : ℕ)) (hobj C) (hobj D)).symm
  have q₂ := fun (C D : TensCat k) (M N : BimodCatB C D) =>
    BrTensModel.arrowsOver_comp_curryMap (q₁ C D) (hone M) (hone N)
  have a₁ := IsSymmetricMonoidalComplete.compArrowsFunctor hA
  have a₁' := IsSymmetricMonoidalComplete.compArrowsFunctor hA'
  refine ⟨isSymmetricTensorFamily_of_objMap φ (fun τ => hobj τ.1.1) (fun τ => hobj τ.1.2.1)
      (fun τ => hobj τ.1.2.2) (fun s => hone s.1.1) (fun s => hone s.1.2.1) (fun s => hone s.1.2.2)
      (fun _ => objMap_homSpaceMapOfEq_idHom _ _) (fun _ => objMap_homSpaceMapOfEq_idHom _ _)
      (fun _ => objMap_homSpaceMapOfEq_idHom _ _) hA.1 (hφ _) (hφ _) (hA.2 _) (hA.2 _) (hA'.2 _)
      (hA'.2 _) h.1, ?_, ?_⟩
  · intro C₁ C₂ C D₁ D₂ D TC TD
    exact isSymmetricTensorFamily_of_objMap_named (Functor.whiskerRight φ (arrowsFunctor 2))
      (q₁ C₁ D₁) (q₁ C₂ D₂) (q₁ C D)
      (T := Σ p : BimodCatB C₁ D₁ × BimodCatB C₂ D₂ × BimodCatB C D,
        BimodCatB.ExternalProduct p.1 p.2.1 TC TD p.2.2)
      (S := fun τ τ' => {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) ×
        (τ.1.2.2 ⟶ τ'.1.2.2) // BimodCatB.IsProductFunctor τ.2 τ'.2 s.1 s.2.1 s.2.2})
      (fun τ => hone τ.1.1) (fun τ => hone τ.1.2.1) (fun τ => hone τ.1.2.2)
      (fun s => htwo s.1.1) (fun s => htwo s.1.2.1) (fun s => htwo s.1.2.2)
      a₁ a₁' ((hφ _).curryMap_app _) ((hφ _).curryMap_app _) (h.2.1 TC TD)
  · intro C₁ C₂ C D₁ D₂ D M M' N N' TC TD Q Q' E E'
    exact isSymmetricTensorFamily_of_objMap_named
      (Functor.whiskerRight φ (arrowsFunctor 2 ⋙ arrowsFunctor 1))
      (q₂ C₁ D₁ M M') (q₂ C₂ D₂ N N') (q₂ C D Q Q')
      (T := Σ p : (M ⟶ M') × (N ⟶ N') × (Q ⟶ Q'),
        {e : BimodCatB.ProductComparison E E' p.1 p.2.1 p.2.2 //
          BimodCatB.IsProductVia E E' p.1 p.2.1 p.2.2 e})
      (S := fun τ τ' => {s : (τ.1.1 ⟶ τ'.1.1) × (τ.1.2.1 ⟶ τ'.1.2.1) ×
        (τ.1.2.2 ⟶ τ'.1.2.2) //
          BimodCatB.IsProductTransformation E E' τ.2.1 τ'.2.1 s.1 s.2.1 s.2.2})
      (fun τ => htwo τ.1.1) (fun τ => htwo τ.1.2.1) (fun τ => htwo τ.1.2.2)
      (fun s => hthree s.1.1) (fun s => hthree s.1.2.1) (fun s => hthree s.1.2.2)
      (IsSymmetricMonoidalComplete.compArrowsFunctor a₁)
      (IsSymmetricMonoidalComplete.compArrowsFunctor a₁')
      (((hφ _).curryMap_app _).curryMap_app _) (((hφ _).curryMap_app _).curryMap_app _)
      (h.2.2 E E')

end Clauses

end BraidedDualizability.Transport.TensPresentation
