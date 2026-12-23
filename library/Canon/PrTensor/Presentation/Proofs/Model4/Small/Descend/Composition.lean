import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Cells

/-!
# Compositions of labelled cells along maps of different universes

Labels of a 4-uple simplicial space that compose as the cells of a sub-4-category of BrTens keep
doing so after a family of maps to a space of another universe. The labels of the target are
given up to equality with the images of the labels of the source.

## Main results

* `BraidedDualizability.BrTensModel.Small.UTrans.isNaturalSpan`
* `BraidedDualizability.BrTensModel.Small.UTrans.matchesComposition`
-/

universe a b u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace PrTensor

open TensorCat.TCPresentation (IsCommutingSquare IsInvertibleArrow homSpaceArrow)
open BrTensPresentation (arrowsOver)

namespace BraidedDualizability.BrTensModel.Small.UTrans

/-- The families commute with the maps from a space of arrows to all arrows of a target. -/
theorem Commutes.arrowsOver {n : ℕ} {Y Z : NUpleSimplicialSpace.{a} (n + 1)}
    {Y₁ Z₁ : NUpleSimplicialSpace.{b} (n + 1)} {S : UTrans Y Y₁} {T : UTrans Z Z₁} {φ : Y ⟶ Z}
    {φ₁ : Y₁ ⟶ Z₁} (h : S.Commutes T φ φ₁) {y y' : Y.Obj} {z z' : Y₁.Obj} (hy : S.obj y = z)
    (hy' : S.obj y' = z') :
    (S.homSpace hy hy').Commutes (T.curry (op ⦋1⦌)) (arrowsOver φ y y') (arrowsOver φ₁ z z') :=
  (S.commutes_homSpaceArrow hy hy').comp (h.curryMap _)

/-- Objects that correspond and maps that commute give images that correspond. -/
theorem obj_objMap_of_eq {n : ℕ} {X X' : NUpleSimplicialSpace.{a} n}
    {Y Y' : NUpleSimplicialSpace.{b} n} {S : UTrans X Y} {T : UTrans X' Y'} {f : X ⟶ X'}
    {g : Y ⟶ Y'} (h : S.Commutes T f g) {x : X.Obj} {y : Y.Obj} (e : S.obj x = y) :
    T.obj (objMap f x) = objMap g y :=
  (obj_objMap h x).trans (congrArg (objMap g) e)

section Spans

variable {m : ℕ} {P A B C : NUpleSimplicialSpace.{a} (m + 1)}
  {P₁ A₁ B₁ C₁ : NUpleSimplicialSpace.{b} (m + 1)} {TP : UTrans P P₁} {TA : UTrans A A₁}
  {TB : UTrans B B₁} {TC : UTrans C C₁} {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C}
  {α₁ : P₁ ⟶ A₁} {β₁ : P₁ ⟶ B₁} {γ₁ : P₁ ⟶ C₁} (hα : TP.Commutes TA α α₁)
  (hβ : TP.Commutes TB β β₁) (hγ : TP.Commutes TC γ γ₁) {T : Type*} {S : T → T → Type*}
  {F : T → A.Obj × B.Obj × C.Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
    (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}
  {F₁ : T → A₁.Obj × B₁.Obj × C₁.Obj}
  {Fm₁ : ∀ {τ τ' : T}, S τ τ' → (A₁.homSpace (F₁ τ).1 (F₁ τ').1).Obj ×
    (B₁.homSpace (F₁ τ).2.1 (F₁ τ').2.1).Obj × (C₁.homSpace (F₁ τ).2.2 (F₁ τ').2.2).Obj}
  (hA : ∀ τ, TA.obj (F τ).1 = (F₁ τ).1) (hB : ∀ τ, TB.obj (F τ).2.1 = (F₁ τ).2.1)
  (hC : ∀ τ, TC.obj (F τ).2.2 = (F₁ τ).2.2)
  (hm : ∀ τ τ' (s : S τ τ'), (TA.homSpace (hA τ) (hA τ')).obj (Fm s).1 = (Fm₁ s).1 ∧
    (TB.homSpace (hB τ) (hB τ')).obj (Fm s).2.1 = (Fm₁ s).2.1 ∧
      (TC.homSpace (hC τ) (hC τ')).obj (Fm s).2.2 = (Fm₁ s).2.2)

include hα hβ hγ hm

/-- Families that commute with three maps carry span families to span families. -/
theorem isSpanFamily {t : T → P.Obj} {u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj}
    (h : TensPresentation.IsSpanFamily α β γ F Fm t u) :
    TensPresentation.IsSpanFamily α₁ β₁ γ₁ F₁ Fm₁ (fun τ => TP.obj (t τ))
      (fun {τ τ'} s => (TP.homSpace (x := t τ) (y := t τ') rfl rfl).obj (u s)) := by
  obtain ⟨i, j, l, hinv, hnat⟩ := h
  let eA : ∀ τ, TA.obj (objMap α (t τ)) = objMap α₁ (TP.obj (t τ)) := fun τ => obj_objMap hα _
  let eB : ∀ τ, TB.obj (objMap β (t τ)) = objMap β₁ (TP.obj (t τ)) := fun τ => obj_objMap hβ _
  let eC : ∀ τ, TC.obj (objMap γ (t τ)) = objMap γ₁ (TP.obj (t τ)) := fun τ => obj_objMap hγ _
  exact ⟨fun τ => (TA.homSpace (eA τ) (hA τ)).obj (i τ),
    fun τ => (TB.homSpace (eB τ) (hB τ)).obj (j τ),
    fun τ => (TC.homSpace (eC τ) (hC τ)).obj (l τ),
    fun τ => ⟨TA.isInvertibleArrow _ _ rfl (hinv τ).1, TB.isInvertibleArrow _ _ rfl (hinv τ).2.1,
      TC.isInvertibleArrow _ _ rfl (hinv τ).2.2⟩, fun {τ τ'} s =>
    ⟨TA.isCommutingSquare (eA τ) (eA τ') (hA τ) (hA τ')
      (obj_objMap (hα.homSpaceMap rfl rfl (eA τ) (eA τ')) _) rfl rfl (hm τ τ' s).1 (hnat s).1,
    TB.isCommutingSquare (eB τ) (eB τ') (hB τ) (hB τ')
      (obj_objMap (hβ.homSpaceMap rfl rfl (eB τ) (eB τ')) _) rfl rfl (hm τ τ' s).2.1
        (hnat s).2.1,
    TC.isCommutingSquare (eC τ) (eC τ') (hC τ) (hC τ')
      (obj_objMap (hγ.homSpaceMap rfl rfl (eC τ) (eC τ')) _) rfl rfl (hm τ τ' s).2.2
        (hnat s).2.2⟩⟩

/-- Families that commute with three maps carry natural spans to natural spans. -/
theorem isNaturalSpan (h : BrTensPresentation.IsNaturalSpan α β γ F Fm) :
    BrTensPresentation.IsNaturalSpan α₁ β₁ γ₁ F₁ Fm₁ := by
  obtain ⟨t, i, j, l, hinv, hnat⟩ := h
  choose u hu using @hnat
  exact (isSpanFamily hα hβ hγ hA hB hC hm (t := t) (u := fun s => u s)
    ⟨i, j, l, hinv, fun s => hu s⟩).isNaturalSpan

end Spans

open BrTensPresentation in
/-- Families carry a natural span whose entries are images of cells under three maps to the one
whose entries are the images of the corresponding cells. -/
theorem isNaturalSpan_objMap {m : ℕ} {P A B C A' B' C' : NUpleSimplicialSpace.{a} (m + 1)}
    {P₁ A₁ B₁ C₁ A₁' B₁' C₁' : NUpleSimplicialSpace.{b} (m + 1)} {TP : UTrans P P₁}
    {TA : UTrans A A₁} {TB : UTrans B B₁} {TC : UTrans C C₁} {TA' : UTrans A' A₁'}
    {TB' : UTrans B' B₁'} {TC' : UTrans C' C₁'} {α : P ⟶ A} {β : P ⟶ B} {γ : P ⟶ C}
    {α₁ : P₁ ⟶ A₁} {β₁ : P₁ ⟶ B₁} {γ₁ : P₁ ⟶ C₁} {p : A' ⟶ A} {q : B' ⟶ B} {r : C' ⟶ C}
    {p₁ : A₁' ⟶ A₁} {q₁ : B₁' ⟶ B₁} {r₁ : C₁' ⟶ C₁} (hα : TP.Commutes TA α α₁)
    (hβ : TP.Commutes TB β β₁) (hγ : TP.Commutes TC γ γ₁) (hp : TA'.Commutes TA p p₁)
    (hq : TB'.Commutes TB q q₁) (hr : TC'.Commutes TC r r₁) {T : Type*} {S : T → T → Type*}
    {x : T → A'.Obj} {y : T → B'.Obj} {z : T → C'.Obj} {x₁ : T → A₁'.Obj} {y₁ : T → B₁'.Obj}
    {z₁ : T → C₁'.Obj} {f : ∀ {τ τ' : T}, S τ τ' → (A'.homSpace (x τ) (x τ')).Obj}
    {g : ∀ {τ τ' : T}, S τ τ' → (B'.homSpace (y τ) (y τ')).Obj}
    {e : ∀ {τ τ' : T}, S τ τ' → (C'.homSpace (z τ) (z τ')).Obj}
    {f₁ : ∀ {τ τ' : T}, S τ τ' → (A₁'.homSpace (x₁ τ) (x₁ τ')).Obj}
    {g₁ : ∀ {τ τ' : T}, S τ τ' → (B₁'.homSpace (y₁ τ) (y₁ τ')).Obj}
    {e₁ : ∀ {τ τ' : T}, S τ τ' → (C₁'.homSpace (z₁ τ) (z₁ τ')).Obj}
    (hx : ∀ τ, TA'.obj (x τ) = x₁ τ) (hy : ∀ τ, TB'.obj (y τ) = y₁ τ)
    (hz : ∀ τ, TC'.obj (z τ) = z₁ τ)
    (hm : ∀ τ τ' (s : S τ τ'), (TA'.homSpace (hx τ) (hx τ')).obj (f s) = f₁ s ∧
      (TB'.homSpace (hy τ) (hy τ')).obj (g s) = g₁ s ∧
        (TC'.homSpace (hz τ) (hz τ')).obj (e s) = e₁ s)
    (h : IsNaturalSpan α β γ (fun τ => (objMap p (x τ), objMap q (y τ), objMap r (z τ)))
      (fun {τ τ'} s => (objMap (homSpaceMap p (x τ) (x τ')) (f s),
        objMap (homSpaceMap q (y τ) (y τ')) (g s),
        objMap (homSpaceMap r (z τ) (z τ')) (e s)))) :
    IsNaturalSpan α₁ β₁ γ₁ (fun τ => (objMap p₁ (x₁ τ), objMap q₁ (y₁ τ), objMap r₁ (z₁ τ)))
      (fun {τ τ'} s => (objMap (homSpaceMap p₁ (x₁ τ) (x₁ τ')) (f₁ s),
        objMap (homSpaceMap q₁ (y₁ τ) (y₁ τ')) (g₁ s),
        objMap (homSpaceMap r₁ (z₁ τ) (z₁ τ')) (e₁ s))) := by
  refine isNaturalSpan hα hβ hγ ?_ ?_ ?_ ?_ h
  · exact fun τ => obj_objMap_of_eq hp (hx τ)
  · exact fun τ => obj_objMap_of_eq hq (hy τ)
  · exact fun τ => obj_objMap_of_eq hr (hz τ)
  · exact fun τ τ' s => ⟨obj_objMap_of_eq (hp.homSpaceMap (hx τ) (hx τ') _ _) (hm τ τ' s).1,
      obj_objMap_of_eq (hq.homSpaceMap (hy τ) (hy τ') _ _) (hm τ τ' s).2.1,
      obj_objMap_of_eq (hr.homSpaceMap (hz τ) (hz τ') _ _) (hm τ τ' s).2.2⟩

variable {k : Type u} [Field k] (S : SubBrTens k) {W : NUpleSimplicialSpace.{a} 4}
  {W₁ : NUpleSimplicialSpace.{b} 4} (T : UTrans W W₁) {obj : S.Obj → W.Obj}
  {obj₁ : S.Obj → W₁.Obj}
  {one : ∀ {X Y : S.Obj}, S.One X Y → (W.homSpace (obj X) (obj Y)).Obj}
  {one₁ : ∀ {X Y : S.Obj}, S.One X Y → (W₁.homSpace (obj₁ X) (obj₁ Y)).Obj}
  {two : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D → ((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj}
  {two₁ : ∀ {X Y : S.Obj} {C D : S.One X Y},
    S.Two C D → ((W₁.homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C) (one₁ D)).Obj}
  {three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
    S.Three M N →
      (((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace (two M) (two N)).Obj}
  {three₁ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D},
    S.Three M N →
      (((W₁.homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C) (one₁ D)).homSpace
        (two₁ M) (two₁ N)).Obj}
  {four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) →
      ((((W.homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).Obj}
  {four₁ : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N},
    (f.1 ⟶ g.1) →
      ((((W₁.homSpace (obj₁ X) (obj₁ Y)).homSpace (one₁ C) (one₁ D)).homSpace
        (two₁ M) (two₁ N)).homSpace (three₁ f) (three₁ g)).Obj}

/-- Labels that compose as the cells of `S` do so after any family that carries them to the
labels of its target. -/
theorem matchesComposition (hobj : ∀ X, T.obj (obj X) = obj₁ X)
    (hone : ∀ {X Y : S.Obj} (C : S.One X Y),
      (T.homSpace (hobj X) (hobj Y)).obj (one C) = one₁ C)
    (htwo : ∀ {X Y : S.Obj} {C D : S.One X Y} (M : S.Two C D),
      ((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).obj (two M) = two₁ M)
    (hthree : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} (F : S.Three M N),
      (((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace
        (htwo M) (htwo N)).obj (three F) = three₁ F)
    (hfour : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}
      (η : f.1 ⟶ g.1),
      ((((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace
        (htwo M) (htwo N)).homSpace (hthree f) (hthree g)).obj (four η) = four₁ η)
    (h : BrTensPresentation.MatchesComposition S W obj @one @two @three @four) :
    BrTensPresentation.MatchesComposition S W₁ obj₁ @one₁ @two₁ @three₁ @four₁ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y Z
    refine isNaturalSpan (T.commutes_compFirst (hobj X) (hobj Y) (hobj Z))
      (T.commutes_compSecond (hobj X) (hobj Y) (hobj Z))
      (T.commutes_compComposite (hobj X) (hobj Y) (hobj Z)) ?_ ?_ ?_ ?_ (h₁ X Y Z)
    · exact fun τ => hone τ.1.1
    · exact fun τ => hone τ.1.2.1
    · exact fun τ => hone τ.1.2.2
    · exact fun τ τ' s => ⟨htwo s.1.1, htwo s.1.2.1, htwo s.1.2.2⟩
  · intro X Y Z C₁ D₁ C₂ D₂ CC DD cC cD
    exact isNaturalSpan_objMap ((T.commutes_compFirst (hobj X) (hobj Y) (hobj Z)).curryMap _)
      ((T.commutes_compSecond (hobj X) (hobj Y) (hobj Z)).curryMap _)
      ((T.commutes_compComposite (hobj X) (hobj Y) (hobj Z)).curryMap _)
      ((T.homSpace (hobj X) (hobj Y)).commutes_homSpaceArrow (hone C₁) (hone D₁))
      ((T.homSpace (hobj Y) (hobj Z)).commutes_homSpaceArrow (hone C₂) (hone D₂))
      ((T.homSpace (hobj X) (hobj Z)).commutes_homSpaceArrow (hone CC) (hone DD))
      (fun τ => htwo τ.1.1) (fun τ => htwo τ.1.2.1) (fun τ => htwo τ.1.2.2)
      (fun τ τ' s => ⟨hthree s.1.1, hthree s.1.2.1, hthree s.1.2.2⟩) (h₂ cC cD)
  · intro X Y Z C₁ D₁ C₂ D₂ CC DD cC cD M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃ p₁ p₂ p₃ hI
    exact isNaturalSpan_objMap
      (((T.commutes_compFirst (hobj X) (hobj Y) (hobj Z)).curryMap _).curryMap _)
      (((T.commutes_compSecond (hobj X) (hobj Y) (hobj Z)).curryMap _).curryMap _)
      (((T.commutes_compComposite (hobj X) (hobj Y) (hobj Z)).curryMap _).curryMap _)
      (((T.homSpace (hobj X) (hobj Y)).commutes_homSpaceArrow (hone C₁) (hone D₁)).arrowsOver
        (htwo M) (htwo M'))
      (((T.homSpace (hobj Y) (hobj Z)).commutes_homSpaceArrow (hone C₂) (hone D₂)).arrowsOver
        (htwo N) (htwo N'))
      (((T.homSpace (hobj X) (hobj Z)).commutes_homSpaceArrow (hone CC) (hone DD)).arrowsOver
        (htwo Q) (htwo Q'))
      (fun j => hthree ⟨Φ₁.obj j, p₁ j⟩) (fun j => hthree ⟨Φ₂.obj j, p₂ j⟩)
      (fun j => hthree ⟨Φ₃.obj j, p₃ j⟩)
      (fun i j e => ⟨hfour (f := ⟨Φ₁.obj i, p₁ i⟩) (g := ⟨Φ₁.obj j, p₁ j⟩) (Φ₁.map e),
        hfour (f := ⟨Φ₂.obj i, p₂ i⟩) (g := ⟨Φ₂.obj j, p₂ j⟩) (Φ₂.map e),
        hfour (f := ⟨Φ₃.obj i, p₃ i⟩) (g := ⟨Φ₃.obj j, p₃ j⟩) (Φ₃.map e)⟩)
      (h₃ p₁ p₂ p₃ hI)
  · intro X Y C D E
    refine isNaturalSpan
      ((T.homSpace (hobj X) (hobj Y)).commutes_compFirst (hone C) (hone D) (hone E))
      ((T.homSpace (hobj X) (hobj Y)).commutes_compSecond (hone C) (hone D) (hone E))
      ((T.homSpace (hobj X) (hobj Y)).commutes_compComposite (hone C) (hone D) (hone E))
      ?_ ?_ ?_ ?_ (h₄ C D E)
    · exact fun τ => htwo τ.1.1
    · exact fun τ => htwo τ.1.2.1
    · exact fun τ => htwo τ.1.2.2
    · exact fun τ τ' s => ⟨hthree s.1.1, hthree s.1.2.1, hthree s.1.2.2⟩
  · intro X Y C D E M M' N N' Q Q' c c' J _ Φ₁ Φ₂ Φ₃ p₁ p₂ p₃ hI
    exact isNaturalSpan_objMap
      (((T.homSpace (hobj X) (hobj Y)).commutes_compFirst (hone C) (hone D) (hone E)).curryMap _)
      (((T.homSpace (hobj X) (hobj Y)).commutes_compSecond (hone C) (hone D) (hone E)).curryMap _)
      (((T.homSpace (hobj X) (hobj Y)).commutes_compComposite
        (hone C) (hone D) (hone E)).curryMap _)
      (((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).commutes_homSpaceArrow
        (htwo M) (htwo M'))
      (((T.homSpace (hobj X) (hobj Y)).homSpace (hone D) (hone E)).commutes_homSpaceArrow
        (htwo N) (htwo N'))
      (((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone E)).commutes_homSpaceArrow
        (htwo Q) (htwo Q'))
      (fun j => hthree ⟨Φ₁.obj j, p₁ j⟩) (fun j => hthree ⟨Φ₂.obj j, p₂ j⟩)
      (fun j => hthree ⟨Φ₃.obj j, p₃ j⟩)
      (fun i j e => ⟨hfour (f := ⟨Φ₁.obj i, p₁ i⟩) (g := ⟨Φ₁.obj j, p₁ j⟩) (Φ₁.map e),
        hfour (f := ⟨Φ₂.obj i, p₂ i⟩) (g := ⟨Φ₂.obj j, p₂ j⟩) (Φ₂.map e),
        hfour (f := ⟨Φ₃.obj i, p₃ i⟩) (g := ⟨Φ₃.obj j, p₃ j⟩) (Φ₃.map e)⟩)
      (h₅ p₁ p₂ p₃ hI)
  · intro X Y C D M N Q
    refine isNaturalSpan
      (((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).commutes_compFirst
        (htwo M) (htwo N) (htwo Q))
      (((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).commutes_compSecond
        (htwo M) (htwo N) (htwo Q))
      (((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).commutes_compComposite
        (htwo M) (htwo N) (htwo Q)) ?_ ?_ ?_ ?_ (h₆ M N Q)
    · exact fun p => hthree p.1
    · exact fun p => hthree p.2
    · exact fun p => hthree _
    · exact fun p q s => ⟨hfour s.1, hfour s.2, hfour _⟩
  · intro X Y C D M N f g h η θ
    exact (((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace
      (htwo M) (htwo N)).isCompositeArrow (hthree f) (hthree g) (hthree h) (hfour η) (hfour θ)
        (hfour (η ≫ θ)) (h₇ η θ)
  · intro X
    exact (T.homSpace (hobj X) (hobj X)).isEquivalentObj (hone _) (T.obj_idHom (hobj X)) (h₈ X)
  · intro X Y C
    exact ((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone C)).isEquivalentObj (htwo _)
      ((T.homSpace (hobj X) (hobj Y)).obj_idHom (hone C)) (h₉ C)
  · intro X Y C D M
    exact (((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace (htwo M)
      (htwo M)).isEquivalentObj (hthree _)
      (((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).obj_idHom (htwo M)) (h₁₀ M)
  · intro X Y C D M N f
    exact ((((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace
      (htwo M) (htwo N)).homSpace (hthree f) (hthree f)).isEquivalentObj (hfour _)
      ((((T.homSpace (hobj X) (hobj Y)).homSpace (hone C) (hone D)).homSpace
        (htwo M) (htwo N)).obj_idHom (hthree f)) (h₁₁ f)

end BraidedDualizability.BrTensModel.Small.UTrans
