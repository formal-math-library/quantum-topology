import Canon.PrTensor.Presentation.Proofs.CompositionLaws.ArrowFamily

/-!
# Functorial families of witnesses

When the functor of two variables of a pair span carries the first two members of a family to the
third, naturally, then the family has witnesses with arrows between them that respect composites and
identities. In a span of 2-fold Segal spaces the same arrows have functorial families of 2-morphisms
between them, for every diagram of 2-morphisms that the functor of two variables on the spaces of
all arrows respects.

## Main definitions

* `BraidedDualizability.Reading.FunctorialFamily`: functorial witnesses in all dimensions.

## Main results

* `BraidedDualizability.Reading.IsPairSpan.exists_functorialFamily`: functorial witnesses.
* `BraidedDualizability.Reading.IsPairSpan.nonempty_functorialFamily`: functorial witnesses in all
  dimensions.
-/

noncomputable section

universe v w w'

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor.TensPresentation (IsSpanFamily)
open TensorCat (IsCompositeArrow)
open TensorCat.TCPresentation (homSpaceArrow)
open BraidedDualizability.TensModel

namespace BraidedDualizability.Reading

/-- Two given objects are the first two images of an object of the apex of a pair span, up to
equivalence. -/
theorem IsPairSpan.exists_isEquivalentObj_sides {m : ℕ}
    {P A B : NUpleSimplicialSpace.{v} (m + 1)} {α : P ⟶ A} {β : P ⟶ B} (h : IsPairSpan α β)
    (x : A.Obj) (y : B.Obj) :
    ∃ t : P.Obj, IsEquivalentObj A (objMap α t) x ∧ IsEquivalentObj B (objMap β t) y := by
  have := h.isEquivalence
  let G := Functor.prod' (hoCat.map α) (hoCat.map β)
  obtain ⟨t, ht⟩ := hoCat.mk_bijective.2 (G.objPreimage (hoCat.mk x, hoCat.mk y))
  have i : G.obj (hoCat.mk t) ≅ (hoCat.mk x, hoCat.mk y) :=
    eqToIso (congrArg G.obj ht) ≪≫ G.objObjPreimageIso _
  exact ⟨t, isEquivalentObj_of_hoCat_iso h.fst_complete ((CategoryTheory.Prod.fst _ _).mapIso i),
    isEquivalentObj_of_hoCat_iso h.snd_complete ((CategoryTheory.Prod.snd _ _).mapIso i)⟩

section One

variable {m : ℕ} {P A B C : NUpleSimplicialSpace.{v} (m + 1)} {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C}
  {T : Type*} {S : T → T → Type*} {F : T → A.Obj × B.Obj × C.Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
    (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}

/-- When the functor of two variables of a pair span carries the first two members of a family to
the third, each triple of the family has a witness. -/
theorem IsPairSpan.exists_isEquivalentObj_triple (h : IsPairSpan α β) (hC : IsCompleteNFoldSegal C)
    (hF : CarriesTriples (h.thirdSide γ) F Fm) (τ : T) :
    ∃ t : P.Obj, IsEquivalentObj A (objMap α t) (F τ).1 ∧
      IsEquivalentObj B (objMap β t) (F τ).2.1 ∧ IsEquivalentObj C (objMap γ t) (F τ).2.2 := by
  obtain ⟨φ, -⟩ := hF
  obtain ⟨t, h₁, h₂⟩ := h.exists_isEquivalentObj_sides (F τ).1 (F τ).2.1
  obtain ⟨a⟩ := hoCat.nonempty_iso_of_isEquivalentObj h₁
  obtain ⟨b⟩ := hoCat.nonempty_iso_of_isEquivalentObj h₂
  exact ⟨t, h₁, h₂, isEquivalentObj_of_hoCat_iso hC
    (identifyThird (h.thirdSideIso γ) (hoCat.mk t) a b (φ τ))⟩

/-- **Functorial families of witnesses.** When the functor of two variables of a pair span carries
the first two members of a family to the third, then the family has witnesses, and arrows between
them, that respect composites and identities. -/
theorem IsPairSpan.exists_functorialFamily (h : IsPairSpan α β) (hC : IsCompleteNFoldSegal C)
    (hF : CarriesTriples (h.thirdSide γ) F Fm) :
    ∃ (t : T → P.Obj) (u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj),
      IsSpanFamily α β γ F Fm t u ∧
      (∀ {τ τ' τ'' : T} (s : S τ τ') (s' : S τ' τ'') (s'' : S τ τ''),
        hoCat.homMk (Fm s).1 ≫ hoCat.homMk (Fm s').1 = hoCat.homMk (Fm s'').1 →
        hoCat.homMk (Fm s).2.1 ≫ hoCat.homMk (Fm s').2.1 = hoCat.homMk (Fm s'').2.1 →
          IsCompositeArrow P (u s) (u s') (u s'')) ∧
      ∀ {τ : T} (s : S τ τ), hoCat.homMk (Fm s).1 = 𝟙 _ → hoCat.homMk (Fm s).2.1 = 𝟙 _ →
        IsEquivalentObj _ (u s) (P.idHom (t τ)) := by
  choose t ht₁ ht₂ using fun τ => h.exists_isEquivalentObj_sides (F τ).1 (F τ).2.1
  obtain ⟨u, -, hu⟩ := h.exists_isSpanFamily hC hF t
    (fun τ => (hoCat.nonempty_iso_of_isEquivalentObj (ht₁ τ)).some)
    fun τ => (hoCat.nonempty_iso_of_isEquivalentObj (ht₂ τ)).some
  exact ⟨t, u, hu⟩

end One

variable {P A B C : NUpleSimplicialSpace.{v} 2} {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C}
  {T : Type*} {S : T → T → Type*} {F : T → A.Obj × B.Obj × C.Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
    (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}

/-- Functorial witnesses, in all dimensions, for a family `F` of triples and a family `Fm` of arrows
between them, through a span of 2-fold Segal spaces: witnesses and arrows between them that respect
composites and identities, and functorial families of 2-morphisms between these arrows, for every
diagram of 2-morphisms that the functor `G` of two variables respects. -/
structure FunctorialFamily (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C) (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj)
    (G : hoCat (A.curry.obj (op ⦋1⦌)) × hoCat (B.curry.obj (op ⦋1⦌)) ⥤
      hoCat (C.curry.obj (op ⦋1⦌))) where
  /-- The witnesses. -/
  obj : T → P.Obj
  /-- The arrows between them. -/
  map : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (obj τ) (obj τ')).Obj
  /-- Their images are the given arrows. -/
  isSpanFamily : IsSpanFamily α β γ F Fm obj map
  /-- Composites go to composites. -/
  isCompositeArrow : ∀ {τ τ' τ'' : T} (s : S τ τ') (s' : S τ' τ'') (s'' : S τ τ''),
    hoCat.homMk (Fm s).1 ≫ hoCat.homMk (Fm s').1 = hoCat.homMk (Fm s'').1 →
    hoCat.homMk (Fm s).2.1 ≫ hoCat.homMk (Fm s').2.1 = hoCat.homMk (Fm s'').2.1 →
      IsCompositeArrow P (map s) (map s') (map s'')
  /-- Identities go to identities. -/
  isEquivalentObj_idHom : ∀ {τ : T} (s : S τ τ), hoCat.homMk (Fm s).1 = 𝟙 _ →
    hoCat.homMk (Fm s).2.1 = 𝟙 _ → IsEquivalentObj _ (map s) (P.idHom (obj τ))
  /-- There are functorial families of 2-morphisms between these arrows. -/
  exists_arrows : ∀ (τ τ' : T) {J : Type w} [Category.{w'} J] (σ : J → S τ τ')
    (m : ∀ {i j : J}, (i ⟶ j) →
      ((A.homSpace (F τ).1 (F τ').1).homSpace (Fm (σ i)).1 (Fm (σ j)).1).Obj ×
        ((B.homSpace (F τ).2.1 (F τ').2.1).homSpace (Fm (σ i)).2.1 (Fm (σ j)).2.1).Obj ×
          ((C.homSpace (F τ).2.2 (F τ').2.2).homSpace (Fm (σ i)).2.2 (Fm (σ j)).2.2).Obj),
    CarriesArrowTriples G (S := fun i j : J => i ⟶ j) (fun i => Fm (σ i)) m →
    (∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
      hoCat.homMk (m s).1 ≫ hoCat.homMk (m s').1 = hoCat.homMk (m (s ≫ s')).1 ∧
        hoCat.homMk (m s).2.1 ≫ hoCat.homMk (m s').2.1 = hoCat.homMk (m (s ≫ s')).2.1) →
    (∀ i : J, hoCat.homMk (m (𝟙 i)).1 = 𝟙 _ ∧ hoCat.homMk (m (𝟙 i)).2.1 = 𝟙 _) →
    ∃ w : ∀ {i j : J}, (i ⟶ j) →
        ((P.homSpace (obj τ) (obj τ')).homSpace (map (σ i)) (map (σ j))).Obj,
      IsSpanFamily (homSpaceArrow P (obj τ) (obj τ') ≫ (curryMap α).app (op ⦋1⦌))
        (homSpaceArrow P (obj τ) (obj τ') ≫ (curryMap β).app (op ⦋1⦌))
        (homSpaceArrow P (obj τ) (obj τ') ≫ (curryMap γ).app (op ⦋1⦌)) (T := J)
        (S := fun i j => i ⟶ j)
        (fun i => (objMap (homSpaceArrow A _ _) (Fm (σ i)).1,
          objMap (homSpaceArrow B _ _) (Fm (σ i)).2.1,
          objMap (homSpaceArrow C _ _) (Fm (σ i)).2.2))
        (fun s => (objMap (homSpaceMap (homSpaceArrow A _ _) _ _) (m s).1,
          objMap (homSpaceMap (homSpaceArrow B _ _) _ _) (m s).2.1,
          objMap (homSpaceMap (homSpaceArrow C _ _) _ _) (m s).2.2))
        (fun i => map (σ i)) w ∧
      (∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
        IsCompositeArrow (P.homSpace (obj τ) (obj τ')) (w s) (w s') (w (s ≫ s'))) ∧
      ∀ i : J, IsEquivalentObj _ (w (𝟙 i)) ((P.homSpace (obj τ) (obj τ')).idHom (map (σ i)))

/-- **Functorial witnesses in all dimensions.** They exist when the functor of two variables of a
pair span carries the first two members of the family to the third, naturally. -/
theorem IsPairSpan.nonempty_functorialFamily (h : IsPairSpan α β) (hC : IsCompleteNFoldSegal C)
    (hF : CarriesTriples (h.thirdSide γ) F Fm) :
    Nonempty (FunctorialFamily.{v, w, w'} α β γ F Fm (h.arrowThirdSide γ)) := by
  choose t ht₁ ht₂ using fun τ => h.exists_isEquivalentObj_sides (F τ).1 (F τ).2.1
  obtain ⟨a, MA⟩ := exists_movedEnds h.fst_complete ht₁
  obtain ⟨b, MB⟩ := exists_movedEnds h.snd_complete ht₂
  obtain ⟨u, hu, hfam, hcomp, hid⟩ := h.exists_isSpanFamily hC hF t a b
  exact ⟨⟨t, @u, hfam, hcomp, hid, fun τ τ' J _ σ m hG hm hm' =>
    h.exists_isSpanFamily_arrows hC (MA τ τ').some (MB τ τ').some (fun i => Fm (σ i)) m hG
      (fun i => u (σ i)) (fun i => hu (σ i)) hm hm'⟩⟩

end BraidedDualizability.Reading

end
