import Canon.PrTensor.Presentation.Proofs.Transport.Spans

/-!
# Functorial families of witnesses along maps

Span families that respect composition and identities of a diagram of labels go along commuting
maps and are reflected by levelwise trivial fibrations.

## Main results

* `exists_functorialSpanFamily_objMap`, `exists_functorialSpanFamily_of_objMap`.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat (IsCompositeArrow)
open PrTensor.TensPresentation (IsSpanFamily)

noncomputable section

namespace BraidedDualizability.Transport

section Diagram

variable {m : ℕ} {P A B C P' A' B' C' : NUpleSimplicialSpace.{v} (m + 1)} {α : P ⟶ A}
  {β : P ⟶ B} {γ : P ⟶ C} {α' : P' ⟶ A'} {β' : P' ⟶ B'} {γ' : P' ⟶ C'} (rP : P ⟶ P')
  {rA : A ⟶ A'} {rB : B ⟶ B'} {rC : C ⟶ C'}
  (hα : α ≫ rA = rP ≫ α') (hβ : β ≫ rB = rP ≫ β') (hγ : γ ≫ rC = rP ≫ γ')
  {J : Type*} [Category J] {fA : J → A.Obj} {fB : J → B.Obj} {fC : J → C.Obj}
  {gA : J → A'.Obj} {gB : J → B'.Obj} {gC : J → C'.Obj}
  {mA : ∀ {i j : J}, (i ⟶ j) → (A.homSpace (fA i) (fA j)).Obj}
  {mB : ∀ {i j : J}, (i ⟶ j) → (B.homSpace (fB i) (fB j)).Obj}
  {mC : ∀ {i j : J}, (i ⟶ j) → (C.homSpace (fC i) (fC j)).Obj}
  {nA : ∀ {i j : J}, (i ⟶ j) → (A'.homSpace (gA i) (gA j)).Obj}
  {nB : ∀ {i j : J}, (i ⟶ j) → (B'.homSpace (gB i) (gB j)).Obj}
  {nC : ∀ {i j : J}, (i ⟶ j) → (C'.homSpace (gC i) (gC j)).Obj}
  (eA : ∀ i, objMap rA (fA i) = gA i) (eB : ∀ i, objMap rB (fB i) = gB i)
  (eC : ∀ i, objMap rC (fC i) = gC i)
  (dA : ∀ {i j : J} (s : i ⟶ j), objMap (homSpaceMapOfEq rA (eA i) (eA j)) (mA s) = nA s)
  (dB : ∀ {i j : J} (s : i ⟶ j), objMap (homSpaceMapOfEq rB (eB i) (eB j)) (mB s) = nB s)
  (dC : ∀ {i j : J} (s : i ⟶ j), objMap (homSpaceMapOfEq rC (eC i) (eC j)) (mC s) = nC s)
  {t : J → P.Obj}

include hα hβ hγ dA dB dC

/-- A span family that respects composition and identities, over given vertices, goes along
commuting maps to one over named images. -/
theorem exists_functorialSpanFamily_objMap
    (h : ∃ u : ∀ {i j : J}, (i ⟶ j) → (P.homSpace (t i) (t j)).Obj,
      IsSpanFamily α β γ (S := fun i j => i ⟶ j) (fun i => (fA i, fB i, fC i))
        (fun s => (mA s, mB s, mC s)) t u ∧
      (∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
        IsCompositeArrow P (u s) (u s') (u (s ≫ s'))) ∧
      ∀ i, IsEquivalentObj _ (u (𝟙 i)) (P.idHom (t i))) :
    ∃ u : ∀ {i j : J}, (i ⟶ j) → (P'.homSpace (objMap rP (t i)) (objMap rP (t j))).Obj,
      IsSpanFamily α' β' γ' (S := fun i j => i ⟶ j) (fun i => (gA i, gB i, gC i))
        (fun s => (nA s, nB s, nC s)) (fun i => objMap rP (t i)) u ∧
      (∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
        IsCompositeArrow P' (u s) (u s') (u (s ≫ s'))) ∧
      ∀ i, IsEquivalentObj _ (u (𝟙 i)) (P'.idHom (objMap rP (t i))) := by
  obtain ⟨u, hu, hc, hi⟩ := h
  exact ⟨fun {i j} s => objMap (homSpaceMap rP (t i) (t j)) (u s),
    isSpanFamily_objMap rP rA rB rC hα hβ hγ (F := fun i => (fA i, fB i, fC i))
      (Fm := fun s => (mA s, mB s, mC s)) (F' := fun i => (gA i, gB i, gC i))
      (Fm' := fun s => (nA s, nB s, nC s)) eA eB eC dA dB dC hu,
    fun s s' => isCompositeArrow_objMap rP (hc s s'),
    fun i => objMap_homSpaceMap_idHom rP (t i) ▸
      isEquivalentObj_objMap (homSpaceMap rP (t i) (t i)) (hi i)⟩

/-- Levelwise trivial fibrations reflect such span families. -/
theorem exists_functorialSpanFamily_of_objMap (tP : IsLevelTrivialFibration rP)
    (tA : IsLevelTrivialFibration rA) (tB : IsLevelTrivialFibration rB)
    (tC : IsLevelTrivialFibration rC)
    (h : ∃ u : ∀ {i j : J}, (i ⟶ j) → (P'.homSpace (objMap rP (t i)) (objMap rP (t j))).Obj,
      IsSpanFamily α' β' γ' (S := fun i j => i ⟶ j) (fun i => (gA i, gB i, gC i))
        (fun s => (nA s, nB s, nC s)) (fun i => objMap rP (t i)) u ∧
      (∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
        IsCompositeArrow P' (u s) (u s') (u (s ≫ s'))) ∧
      ∀ i, IsEquivalentObj _ (u (𝟙 i)) (P'.idHom (objMap rP (t i)))) :
    ∃ u : ∀ {i j : J}, (i ⟶ j) → (P.homSpace (t i) (t j)).Obj,
      IsSpanFamily α β γ (S := fun i j => i ⟶ j) (fun i => (fA i, fB i, fC i))
        (fun s => (mA s, mB s, mC s)) t u ∧
      (∀ {i j l : J} (s : i ⟶ j) (s' : j ⟶ l),
        IsCompositeArrow P (u s) (u s') (u (s ≫ s'))) ∧
      ∀ i, IsEquivalentObj _ (u (𝟙 i)) (P.idHom (t i)) := by
  obtain ⟨u', hu', hc, hi⟩ := h
  choose u hu using fun (i j : J) (s : i ⟶ j) =>
    (tP.homSpaceMap (t i) (t j)).exists_objMap_eq (u' s)
  obtain rfl : @u' = fun i j s => objMap (homSpaceMap rP (t i) (t j)) (u i j s) :=
    funext fun i => funext fun j => funext fun s => (hu i j s).symm
  exact ⟨fun {i j} s => u i j s,
    isSpanFamily_of_objMap rP rA rB rC hα hβ hγ (F := fun i => (fA i, fB i, fC i))
      (Fm := fun s => (mA s, mB s, mC s)) (F' := fun i => (gA i, gB i, gC i))
      (Fm' := fun s => (nA s, nB s, nC s)) eA eB eC dA dB dC tA tB tC hu',
    fun s s' => tP.isCompositeArrow_of_map (hc s s'),
    fun i => ((tP.homSpaceMap (t i) (t i)).isEquivalentObj_iff rfl
      (objMap_homSpaceMap_idHom rP (t i))).1 (hi i)⟩

end Diagram

end BraidedDualizability.Transport
