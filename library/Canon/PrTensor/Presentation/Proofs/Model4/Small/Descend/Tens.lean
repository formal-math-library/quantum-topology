import Canon.Lemmas.PrTensor.TensLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Presentation

/-!
# Labels of the Morita 3-category along families of maps of different universes

A natural family of maps over `Γ`, possibly between two universes, that at one point is an
equivalence of cells carries labels by the 3-category of tensor categories to labels of its target.

## Main results

* `BraidedDualizability.BrTensModel.Small.UTrans.tensMatchesComposition`,
  `BraidedDualizability.BrTensModel.Small.UTrans.tensMatchesProduct`: the clauses on composition
  and product.
* `BraidedDualizability.BrTensModel.Small.UTrans.nonempty_tensLabels`
-/

universe a b u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open scoped Bicategory

open TensorCat (IsCompositeArrow)
open TensorCat.TCPresentation (homSpaceArrow arrowsFunctor)
open TensPresentation (IsSpanFamily)

namespace BraidedDualizability.BrTensModel.Small.UTrans

/-- Families that commute with three maps carry span families that respect composition and
identities to such span families. -/
theorem exists_functorialSpanFamily {m : ℕ} {P A B C : NUpleSimplicialSpace.{a} (m + 1)}
    {P₁ A₁ B₁ C₁ : NUpleSimplicialSpace.{b} (m + 1)} {TP : UTrans P P₁} {TA : UTrans A A₁}
    {TB : UTrans B B₁} {TC : UTrans C C₁} {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C}
    {α₁ : P₁ ⟶ A₁} {β₁ : P₁ ⟶ B₁} {γ₁ : P₁ ⟶ C₁} (hα : TP.Commutes TA α α₁)
    (hβ : TP.Commutes TB β β₁) (hγ : TP.Commutes TC γ γ₁) {J : Type*} [Category J]
    {x : J → A.Obj} {y : J → B.Obj} {z : J → C.Obj} {x₁ : J → A₁.Obj} {y₁ : J → B₁.Obj}
    {z₁ : J → C₁.Obj} {f : ∀ {i j : J}, (i ⟶ j) → (A.homSpace (x i) (x j)).Obj}
    {g : ∀ {i j : J}, (i ⟶ j) → (B.homSpace (y i) (y j)).Obj}
    {e : ∀ {i j : J}, (i ⟶ j) → (C.homSpace (z i) (z j)).Obj}
    {f₁ : ∀ {i j : J}, (i ⟶ j) → (A₁.homSpace (x₁ i) (x₁ j)).Obj}
    {g₁ : ∀ {i j : J}, (i ⟶ j) → (B₁.homSpace (y₁ i) (y₁ j)).Obj}
    {e₁ : ∀ {i j : J}, (i ⟶ j) → (C₁.homSpace (z₁ i) (z₁ j)).Obj}
    (hx : ∀ i, TA.obj (x i) = x₁ i) (hy : ∀ i, TB.obj (y i) = y₁ i)
    (hz : ∀ i, TC.obj (z i) = z₁ i)
    (hm : ∀ i j (s : i ⟶ j), (TA.homSpace (hx i) (hx j)).obj (f s) = f₁ s ∧
      (TB.homSpace (hy i) (hy j)).obj (g s) = g₁ s ∧
        (TC.homSpace (hz i) (hz j)).obj (e s) = e₁ s) {t : J → P.Obj}
    (h : ∃ w : ∀ {i j : J}, (i ⟶ j) → (P.homSpace (t i) (t j)).Obj,
      IsSpanFamily α β γ (S := fun i j => i ⟶ j) (fun i => (x i, y i, z i))
        (fun s => (f s, g s, e s)) t w ∧
      (∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
        IsCompositeArrow P (w s) (w s') (w (s ≫ s'))) ∧
      ∀ i, IsEquivalentObj _ (w (𝟙 i)) (P.idHom (t i))) :
    ∃ w : ∀ {i j : J}, (i ⟶ j) → (P₁.homSpace (TP.obj (t i)) (TP.obj (t j))).Obj,
      IsSpanFamily α₁ β₁ γ₁ (S := fun i j => i ⟶ j) (fun i => (x₁ i, y₁ i, z₁ i))
        (fun s => (f₁ s, g₁ s, e₁ s)) (fun i => TP.obj (t i)) w ∧
      (∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
        IsCompositeArrow P₁ (w s) (w s') (w (s ≫ s'))) ∧
      ∀ i, IsEquivalentObj _ (w (𝟙 i)) (P₁.idHom (TP.obj (t i))) := by
  obtain ⟨w, hw, hc, hi⟩ := h
  exact ⟨fun {i j} s => (TP.homSpace (x := t i) (y := t j) rfl rfl).obj (w s),
    isSpanFamily hα hβ hγ (F := fun i => (x i, y i, z i)) (Fm := fun s => (f s, g s, e s))
      (F₁ := fun i => (x₁ i, y₁ i, z₁ i)) (Fm₁ := fun s => (f₁ s, g₁ s, e₁ s)) hx hy hz hm hw,
    fun s s' => TP.isCompositeArrow rfl rfl rfl rfl rfl rfl (hc s s'),
    fun i => (TP.homSpace rfl rfl).isEquivalentObj rfl (TP.obj_idHom rfl) (hi i)⟩

variable {k : Type u} [Field k]

section Clauses

variable {W : NUpleSimplicialSpace.{a} 3} {W₁ : NUpleSimplicialSpace.{b} 3} (T : UTrans W W₁)
  {obj : TensCat k → W.Obj} {obj₁ : TensCat k → W₁.Obj}
  {one : ∀ {C D : TensCat k}, BimodCatB C D → (W.homSpace (obj C) (obj D)).Obj}
  {one₁ : ∀ {C D : TensCat k}, BimodCatB C D → (W₁.homSpace (obj₁ C) (obj₁ D)).Obj}
  {two : ∀ {C D : TensCat k} {M N : BimodCatB C D},
    (M ⟶ N) → ((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj}
  {two₁ : ∀ {C D : TensCat k} {M N : BimodCatB C D},
    (M ⟶ N) → ((W₁.homSpace (obj₁ C) (obj₁ D)).homSpace (one₁ M) (one₁ N)).Obj}
  {three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
    (f ⟶ g) →
      (((W.homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace (two f) (two g)).Obj}
  {three₁ : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
    (f ⟶ g) → (((W₁.homSpace (obj₁ C) (obj₁ D)).homSpace (one₁ M) (one₁ N)).homSpace
      (two₁ f) (two₁ g)).Obj}
  (hobj : ∀ C, T.obj (obj C) = obj₁ C)
  (hone : ∀ {C D : TensCat k} (M : BimodCatB C D),
    (T.homSpace (hobj C) (hobj D)).obj (one M) = one₁ M)
  (htwo : ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N),
    ((T.homSpace (hobj C) (hobj D)).homSpace (hone M) (hone N)).obj (two f) = two₁ f)
  (hthree : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η : f ⟶ g),
    (((T.homSpace (hobj C) (hobj D)).homSpace (hone M) (hone N)).homSpace
      (htwo f) (htwo g)).obj (three η) = three₁ η)

include hthree

/-- Labels of identities go to labels of identities. -/
theorem labelsIdentities (h : TensPresentation.LabelsIdentities obj @one @two @three) :
    TensPresentation.LabelsIdentities obj₁ @one₁ @two₁ @three₁ :=
  ⟨fun C => (T.homSpace (hobj C) (hobj C)).isEquivalentObj (hone _) (T.obj_idHom (hobj C)) (h.1 C),
    fun {C D} M => ((T.homSpace (hobj C) (hobj D)).homSpace (hone M) (hone M)).isEquivalentObj
      (htwo _) ((T.homSpace (hobj C) (hobj D)).obj_idHom (hone M)) (h.2.1 M),
    fun {C D M N} f => (((T.homSpace (hobj C) (hobj D)).homSpace (hone M) (hone N)).homSpace
      (htwo f) (htwo f)).isEquivalentObj (hthree _)
        (((T.homSpace (hobj C) (hobj D)).homSpace (hone M) (hone N)).obj_idHom (htwo f)) (h.2.2 f)⟩

/-- Labels that compose as in the Morita 3-category of tensor categories do so after any family
that carries them to the labels of a complete target. -/
theorem tensMatchesComposition (hW₁ : IsCompleteNFoldSegal W₁)
    (h : TensPresentation.MatchesComposition obj @one @two @three) :
    TensPresentation.MatchesComposition obj₁ @one₁ @two₁ @three₁ := by
  refine ⟨hW₁, fun C D E => ?_, fun {C D} M N Q => ?_, fun {C D M N f g f'} η θ => ?_⟩
  · obtain ⟨t, u, hs, hc, hi, hJ⟩ := h.2.1 C D E
    let R := T.compSpace (hobj C) (hobj D) (hobj E)
    have c₁ := T.commutes_compFirst (hobj C) (hobj D) (hobj E)
    have c₂ := T.commutes_compSecond (hobj C) (hobj D) (hobj E)
    have c₃ := T.commutes_compComposite (hobj C) (hobj D) (hobj E)
    refine ⟨fun τ => R.obj (t τ), fun {τ τ'} s =>
      (R.homSpace (x := t τ) (y := t τ') rfl rfl).obj (u s), ?_,
      fun s s' s'' e => R.isCompositeArrow rfl rfl rfl rfl rfl rfl (hc s s' s'' e),
      fun {τ} s e => (R.homSpace rfl rfl).isEquivalentObj rfl (R.obj_idHom rfl) (hi s e),
      fun τ τ' => ?_⟩
    · exact isSpanFamily c₁ c₂ c₃
        (T := TensPresentation.PresentedComposite C D E)
        (S := fun τ τ' => TensPresentation.InducedTriple τ τ')
        (F := fun τ => (one τ.1.1, one τ.1.2.1, one τ.1.2.2))
        (Fm := fun s => (two s.1.1, two s.1.2.1, two s.1.2.2))
        (F₁ := fun τ => (one₁ τ.1.1, one₁ τ.1.2.1, one₁ τ.1.2.2))
        (Fm₁ := fun s => (two₁ s.1.1, two₁ s.1.2.1, two₁ s.1.2.2))
        (fun τ => hone τ.1.1) (fun τ => hone τ.1.2.1) (fun τ => hone τ.1.2.2)
        (fun _ _ s => ⟨htwo s.1.1, htwo s.1.2.1, htwo s.1.2.2⟩) hs
    intro J _ Φ₁ Φ₂ Φ₃ hΦ v
    have q₁ := (T.homSpace (hobj C) (hobj D)).commutes_homSpaceArrow (hone τ.1.1) (hone τ'.1.1)
    have q₂ := (T.homSpace (hobj D) (hobj E)).commutes_homSpaceArrow (hone τ.1.2.1)
      (hone τ'.1.2.1)
    have q₃ := (T.homSpace (hobj C) (hobj E)).commutes_homSpaceArrow (hone τ.1.2.2)
      (hone τ'.1.2.2)
    have r := R.commutes_homSpaceArrow (x := t τ) (y := t τ') rfl rfl
    exact exists_functorialSpanFamily (r.comp (c₁.curryMap _)) (r.comp (c₂.curryMap _))
      (r.comp (c₃.curryMap _)) (fun i => obj_objMap_of_eq q₁ (htwo (Φ₁.obj i)))
      (fun i => obj_objMap_of_eq q₂ (htwo (Φ₂.obj i)))
      (fun i => obj_objMap_of_eq q₃ (htwo (Φ₃.obj i)))
      (fun i j s => ⟨obj_objMap_of_eq (q₁.homSpaceMap (htwo _) (htwo _) _ _) (hthree (Φ₁.map s)),
        obj_objMap_of_eq (q₂.homSpaceMap (htwo _) (htwo _) _ _) (hthree (Φ₂.map s)),
        obj_objMap_of_eq (q₃.homSpaceMap (htwo _) (htwo _) _ _) (hthree (Φ₃.map s))⟩)
      (hJ τ τ' hΦ)
  · obtain ⟨t, h₂⟩ := h.2.2.1 M N Q
    let R := (T.homSpace (hobj C) (hobj D)).compSpace (hone M) (hone N) (hone Q)
    exact ⟨fun p => R.obj (t p), exists_functorialSpanFamily (J := (M ⟶ N) × (N ⟶ Q))
      ((T.homSpace (hobj C) (hobj D)).commutes_compFirst (hone M) (hone N) (hone Q))
      ((T.homSpace (hobj C) (hobj D)).commutes_compSecond (hone M) (hone N) (hone Q))
      ((T.homSpace (hobj C) (hobj D)).commutes_compComposite (hone M) (hone N) (hone Q))
      (fun p => htwo p.1) (fun p => htwo p.2) (fun p => htwo (p.1 ≫ p.2))
      (fun p q s => ⟨hthree (Prod.fst s), hthree (Prod.snd s),
        hthree ((Prod.fst s ▷ p.2) ≫ (q.1 ◁ Prod.snd s))⟩) h₂⟩
  · exact ((T.homSpace (hobj C) (hobj D)).homSpace (hone M) (hone N)).isCompositeArrow (htwo f)
      (htwo g) (htwo f') (hthree η) (hthree θ) (hthree (η ≫ θ)) (h.2.2.2 η θ)

end Clauses

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{a} 3}
  {A₁ : SegalGamma ⥤ NUpleSimplicialSpace.{b} 3} (U : ∀ m, UTrans (A.obj m) (A₁.obj m))
  (hU : ∀ {m m'} (φ : m ⟶ m'), (U m).Commutes (U m') (A.map φ) (A₁.map φ))

include hU

/-- Labels whose product is the Deligne–Kelly product keep it along any family over `Γ` that
carries them to the labels of a symmetric monoidal target. -/
theorem tensMatchesProduct {obj : TensCat k → (A.obj (1 : ℕ)).Obj}
    {obj₁ : TensCat k → (A₁.obj (1 : ℕ)).Obj}
    {one : ∀ {C D : TensCat k}, BimodCatB C D → ((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).Obj}
    {one₁ : ∀ {C D : TensCat k},
      BimodCatB C D → ((A₁.obj (1 : ℕ)).homSpace (obj₁ C) (obj₁ D)).Obj}
    {two : ∀ {C D : TensCat k} {M N : BimodCatB C D},
      (M ⟶ N) → (((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).Obj}
    {two₁ : ∀ {C D : TensCat k} {M N : BimodCatB C D},
      (M ⟶ N) → (((A₁.obj (1 : ℕ)).homSpace (obj₁ C) (obj₁ D)).homSpace (one₁ M) (one₁ N)).Obj}
    {three : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N}, (f ⟶ g) →
      ((((A.obj (1 : ℕ)).homSpace (obj C) (obj D)).homSpace (one M) (one N)).homSpace
        (two f) (two g)).Obj}
    {three₁ : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N}, (f ⟶ g) →
      ((((A₁.obj (1 : ℕ)).homSpace (obj₁ C) (obj₁ D)).homSpace (one₁ M) (one₁ N)).homSpace
        (two₁ f) (two₁ g)).Obj} (hA₁ : IsSymmetricMonoidal A₁)
    (hobj : ∀ C, (U _).obj (obj C) = obj₁ C)
    (hone : ∀ {C D : TensCat k} (M : BimodCatB C D),
      ((U _).homSpace (hobj C) (hobj D)).obj (one M) = one₁ M)
    (htwo : ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N),
      (((U _).homSpace (hobj C) (hobj D)).homSpace (hone M) (hone N)).obj (two f) = two₁ f)
    (hthree : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η : f ⟶ g),
      ((((U _).homSpace (hobj C) (hobj D)).homSpace (hone M) (hone N)).homSpace
        (htwo f) (htwo g)).obj (three η) = three₁ η)
    (h : TensPresentation.MatchesProduct A obj @one @two @three) :
    TensPresentation.MatchesProduct A₁ obj₁ @one₁ @two₁ @three₁ := by
  have c := fun C D : TensCat k => (U (1 : ℕ)).commutes_homSpaceArrow (hobj C) (hobj D)
  have d := fun {C D : TensCat k} (M N : BimodCatB C D) => (c C D).arrowsOver (hone M) (hone N)
  refine ⟨isSymmetricTensorFamily U hU hA₁ (fun τ => hobj τ.1.1) (fun τ => hobj τ.1.2.1)
    (fun τ => hobj τ.1.2.2) (fun τ τ' s => ⟨hone s.1.1, hone s.1.2.1, hone s.1.2.2⟩)
    (fun β => ⟨(U _).obj_idHom (hobj β.1.2.1), (U _).obj_idHom (hobj β.1.1),
      (U _).obj_idHom (hobj β.1.2.2)⟩) h.1, ?_, ?_⟩
  · intro C₁ C₂ C D₁ D₂ D TC TD
    exact isSymmetricTensorFamily (A := A ⋙ arrowsFunctor 2) (A₁ := A₁ ⋙ arrowsFunctor 2)
      (fun m => (U m).curry _) (fun φ => (hU φ).curryMap _) hA₁.comp_arrowsFunctor
      (fun τ => obj_objMap_of_eq (c _ _) (hone τ.1.1))
      (fun τ => obj_objMap_of_eq (c _ _) (hone τ.1.2.1))
      (fun τ => obj_objMap_of_eq (c _ _) (hone τ.1.2.2))
      (fun τ τ' s =>
        ⟨obj_objMap_of_eq ((c _ _).homSpaceMap (hone _) (hone _) _ _) (htwo s.1.1),
          obj_objMap_of_eq ((c _ _).homSpaceMap (hone _) (hone _) _ _) (htwo s.1.2.1),
          obj_objMap_of_eq ((c _ _).homSpaceMap (hone _) (hone _) _ _) (htwo s.1.2.2)⟩)
      (fun β => β.elim) (h.2.1 TC TD)
  · intro C₁ C₂ C D₁ D₂ D M M' N N' TC TD Q Q' E E'
    exact isSymmetricTensorFamily (A := A ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (A₁ := A₁ ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
      (fun m => ((U m).curry _).curry _) (fun φ => ((hU φ).curryMap _).curryMap _)
      hA₁.comp_arrowsFunctor.comp_arrowsFunctor
      (fun τ => obj_objMap_of_eq (d _ _) (htwo τ.1.1))
      (fun τ => obj_objMap_of_eq (d _ _) (htwo τ.1.2.1))
      (fun τ => obj_objMap_of_eq (d _ _) (htwo τ.1.2.2))
      (fun τ τ' s =>
        ⟨obj_objMap_of_eq ((d _ _).homSpaceMap (htwo _) (htwo _) _ _) (hthree s.1.1),
          obj_objMap_of_eq ((d _ _).homSpaceMap (htwo _) (htwo _) _ _) (hthree s.1.2.1),
          obj_objMap_of_eq ((d _ _).homSpaceMap (htwo _) (htwo _) _ _) (hthree s.1.2.2)⟩)
      (fun β => β.elim) (h.2.2 E E')

/-- A natural family over `Γ` that is an equivalence of cells at one point carries labels by the
3-category of tensor categories to labels of a symmetric monoidal complete target. -/
theorem nonempty_tensLabels (hA₁ : IsSymmetricMonoidalComplete A₁)
    (hT : IsCellEquivalence (U (1 : ℕ))) (P : TensLabels k A) : Nonempty (TensLabels k A₁) := by
  obtain ⟨obj₁, hobj⟩ : ∃ o : TensCat k → (A₁.obj (1 : ℕ)).Obj,
      ∀ C, (U (1 : ℕ)).obj (P.obj C) = o C := ⟨_, fun _ => rfl⟩
  obtain ⟨one₁, hone⟩ : ∃ o : ∀ {C D : TensCat k}, BimodCatB C D →
      ((A₁.obj (1 : ℕ)).homSpace (obj₁ C) (obj₁ D)).Obj, ∀ {C D : TensCat k} (M : BimodCatB C D),
      ((U (1 : ℕ)).homSpace (hobj C) (hobj D)).obj (P.one M) = o M :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨two₁, htwo⟩ : ∃ o : ∀ {C D : TensCat k} {M N : BimodCatB C D}, (M ⟶ N) →
      (((A₁.obj (1 : ℕ)).homSpace (obj₁ C) (obj₁ D)).homSpace (one₁ M) (one₁ N)).Obj,
      ∀ {C D : TensCat k} {M N : BimodCatB C D} (f : M ⟶ N),
      (((U (1 : ℕ)).homSpace (hobj C) (hobj D)).homSpace (hone M) (hone N)).obj (P.two f) =
        o f :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨three₁, hthree⟩ : ∃ o : ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N},
      (f ⟶ g) → ((((A₁.obj (1 : ℕ)).homSpace (obj₁ C) (obj₁ D)).homSpace (one₁ M)
        (one₁ N)).homSpace (two₁ f) (two₁ g)).Obj,
      ∀ {C D : TensCat k} {M N : BimodCatB C D} {f g : M ⟶ N} (η : f ⟶ g),
      ((((U (1 : ℕ)).homSpace (hobj C) (hobj D)).homSpace (hone M) (hone N)).homSpace (htwo f)
        (htwo g)).obj (P.three η) = o η :=
    ⟨_, fun _ => rfl⟩
  have c₀ := hA₁.2 (1 : ℕ)
  have e₁ := fun C D : TensCat k => hT.homSpace_of_eq (hobj C) (hobj D)
  have e₂ := fun {C D : TensCat k} (M N : BimodCatB C D) =>
    (e₁ C D).homSpace_of_eq (hone M) (hone N)
  have e₃ := fun {C D : TensCat k} {M N : BimodCatB C D} (f g : M ⟶ N) =>
    (e₂ M N).homSpace_of_eq (htwo f) (htwo g)
  have c₁ := fun C D : TensCat k => isCompleteNFoldSegal_homSpace c₀ (obj₁ C) (obj₁ D)
  have c₂ := fun {C D : TensCat k} (M N : BimodCatB C D) =>
    isCompleteNFoldSegal_homSpace (c₁ C D) (one₁ M) (one₁ N)
  have c₃ := fun {C D : TensCat k} {M N : BimodCatB C D} (f g : M ⟶ N) =>
    isCompleteNFoldSegal_homSpace (c₂ M N) (two₁ f) (two₁ g)
  exact ⟨{
    obj := obj₁
    one := one₁
    two := two₁
    three := three₁
    obj_essSurj := exists_label _ c₀ hobj P.obj_essSurj hT.exists_obj
    one_essSurj := fun {C D} => exists_label _ (c₁ C D) hone P.one_essSurj (e₁ C D).exists_obj
    two_essSurj := fun {C D M N} =>
      exists_label _ (c₂ M N) htwo P.two_essSurj (e₂ M N).exists_obj
    three_surjective := fun {C D M N f g} =>
      exists_label _ (c₃ f g) hthree P.three_surjective (e₃ f g).exists_obj
    three_injective := fun {C D M N f g} η θ h => P.three_injective η θ
      ((e₃ f g).isEquivalentObj_of_obj _ _ (by rw [hthree η, hthree θ]; exact h))
    three_discrete := fun {C D M N} f g =>
      (e₃ f g).isHomotopyDiscrete (P.three_discrete f g)
    labelsIdentities := labelsIdentities (U (1 : ℕ)) hobj hone htwo hthree P.labelsIdentities
    matchesComposition :=
      tensMatchesComposition (U (1 : ℕ)) hobj hone htwo hthree c₀ P.matchesComposition
    monoidal := hA₁
    obj_vect := by rw [← hobj]; exact UTrans.isUnitObj U hU hA₁.1 P.obj_vect
    matchesProduct := tensMatchesProduct U hU hA₁.1 hobj hone htwo hthree P.matchesProduct }⟩

end BraidedDualizability.BrTensModel.Small.UTrans
