import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Transport.TensorFamilies

/-!
# Spans along maps of n-uple simplicial spaces

The relations by which a presentation matches composition, `IsSpanFamily` and `IsNaturalSpan`,
go along commuting maps and are reflected by levelwise trivial fibrations.

## Main results

* `isSpanFamily_objMap`, `isSpanFamily_of_objMap`
* `isNaturalSpan_objMap`, `isNaturalSpan_of_objMap`
-/

universe v

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace BraidedDualizability.Transport

open _root_.PrTensor

open BrTensPresentation (IsNaturalSpan)
open TensPresentation (IsSpanFamily)

section Spans

variable {m : ℕ} {P A B C P' A' B' C' : NUpleSimplicialSpace.{v} (m + 1)} {α : P ⟶ A}
  {β : P ⟶ B} {γ : P ⟶ C} {α' : P' ⟶ A'} {β' : P' ⟶ B'} {γ' : P' ⟶ C'} (rP : P ⟶ P')
  (rA : A ⟶ A') (rB : B ⟶ B') (rC : C ⟶ C')
  (hα : α ≫ rA = rP ≫ α') (hβ : β ≫ rB = rP ≫ β') (hγ : γ ≫ rC = rP ≫ γ')
  {T : Type*} {S : T → T → Type*} {F : T → A.Obj × B.Obj × C.Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
    (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj}
  {F' : T → A'.Obj × B'.Obj × C'.Obj}
  {Fm' : ∀ {τ τ' : T}, S τ τ' → (A'.homSpace (F' τ).1 (F' τ').1).Obj ×
    (B'.homSpace (F' τ).2.1 (F' τ').2.1).Obj × (C'.homSpace (F' τ).2.2 (F' τ').2.2).Obj}
  (hA : ∀ τ, objMap rA (F τ).1 = (F' τ).1) (hB : ∀ τ, objMap rB (F τ).2.1 = (F' τ).2.1)
  (hC : ∀ τ, objMap rC (F τ).2.2 = (F' τ).2.2)
  (hAm : ∀ {τ τ' : T} (s : S τ τ'),
    objMap (homSpaceMapOfEq rA (hA τ) (hA τ')) (Fm s).1 = (Fm' s).1)
  (hBm : ∀ {τ τ' : T} (s : S τ τ'),
    objMap (homSpaceMapOfEq rB (hB τ) (hB τ')) (Fm s).2.1 = (Fm' s).2.1)
  (hCm : ∀ {τ τ' : T} (s : S τ τ'),
    objMap (homSpaceMapOfEq rC (hC τ) (hC τ')) (Fm s).2.2 = (Fm' s).2.2)

include hα hβ hγ hAm hBm hCm

/-- A span family goes along commuting maps. -/
theorem isSpanFamily_objMap {t : T → P.Obj}
    {u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj}
    (h : IsSpanFamily α β γ F Fm t u) :
    IsSpanFamily α' β' γ' F' Fm' (fun τ => objMap rP (t τ))
      (fun {τ τ'} s => objMap (homSpaceMap rP (t τ) (t τ')) (u s)) := by
  obtain ⟨a, b, c, hinv, hnat⟩ := h
  obtain ⟨a', ia, na⟩ := exists_naturalArrows_objMap rP hα hA hAm (u := u)
    ⟨a, fun τ => (hinv τ).1, fun s => (hnat s).1⟩
  obtain ⟨b', ib, nb⟩ := exists_naturalArrows_objMap rP hβ hB hBm (u := u)
    ⟨b, fun τ => (hinv τ).2.1, fun s => (hnat s).2.1⟩
  obtain ⟨c', ic, nc⟩ := exists_naturalArrows_objMap rP hγ hC hCm (u := u)
    ⟨c, fun τ => (hinv τ).2.2, fun s => (hnat s).2.2⟩
  exact ⟨a', b', c', fun τ => ⟨ia τ, ib τ, ic τ⟩, fun s => ⟨na s, nb s, nc s⟩⟩

/-- A natural span goes along commuting maps. -/
theorem isNaturalSpan_objMap (h : IsNaturalSpan α β γ F Fm) : IsNaturalSpan α' β' γ' F' Fm' := by
  obtain ⟨t, a, b, c, hinv, hnat⟩ := h
  choose u hu using @hnat
  exact (isSpanFamily_objMap rP rA rB rC hα hβ hγ hA hB hC hAm hBm hCm
    (t := t) (u := fun s => u s) ⟨a, b, c, hinv, fun s => hu s⟩).isNaturalSpan

/-- Levelwise trivial fibrations reflect span families. -/
theorem isSpanFamily_of_objMap (tA : IsLevelTrivialFibration rA) (tB : IsLevelTrivialFibration rB)
    (tC : IsLevelTrivialFibration rC) {t : T → P.Obj}
    {u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj}
    (h : IsSpanFamily α' β' γ' F' Fm' (fun τ => objMap rP (t τ))
      (fun {τ τ'} s => objMap (homSpaceMap rP (t τ) (t τ')) (u s))) :
    IsSpanFamily α β γ F Fm t u := by
  obtain ⟨a', b', c', hinv, hnat⟩ := h
  obtain ⟨a, ia, na⟩ := exists_naturalArrows_of_objMap rP hα hA hAm (u := u) tA
    ⟨a', fun τ => (hinv τ).1, fun s => (hnat s).1⟩
  obtain ⟨b, ib, nb⟩ := exists_naturalArrows_of_objMap rP hβ hB hBm (u := u) tB
    ⟨b', fun τ => (hinv τ).2.1, fun s => (hnat s).2.1⟩
  obtain ⟨c, ic, nc⟩ := exists_naturalArrows_of_objMap rP hγ hC hCm (u := u) tC
    ⟨c', fun τ => (hinv τ).2.2, fun s => (hnat s).2.2⟩
  exact ⟨a, b, c, fun τ => ⟨ia τ, ib τ, ic τ⟩, fun s => ⟨na s, nb s, nc s⟩⟩

/-- Levelwise trivial fibrations reflect natural spans. -/
theorem isNaturalSpan_of_objMap (tP : IsLevelTrivialFibration rP)
    (tA : IsLevelTrivialFibration rA) (tB : IsLevelTrivialFibration rB)
    (tC : IsLevelTrivialFibration rC) (h : IsNaturalSpan α' β' γ' F' Fm') :
    IsNaturalSpan α β γ F Fm := by
  obtain ⟨t', a, b, c, hinv, hnat⟩ := h
  choose u' hu using @hnat
  choose t ht using fun τ => tP.exists_objMap_eq (t' τ)
  obtain rfl : t' = fun τ => objMap rP (t τ) := funext fun τ => (ht τ).symm
  choose u hu' using fun (τ τ' : T) (s : S τ τ') =>
    (tP.homSpaceMap (t τ) (t τ')).exists_objMap_eq (u' s)
  refine (isSpanFamily_of_objMap rP rA rB rC hα hβ hγ hA hB hC hAm hBm hCm tA tB tC
    (t := t) (u := fun {τ τ'} s => u τ τ' s) ⟨a, b, c, hinv, fun {τ τ'} s => ?_⟩).isNaturalSpan
  simp only [hu']
  exact hu s

end Spans

end BraidedDualizability.Transport
