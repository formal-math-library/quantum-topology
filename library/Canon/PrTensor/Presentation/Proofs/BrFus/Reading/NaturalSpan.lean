/-
Natural spans of a presentation, read in homotopy categories.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.NaturalFamily
import Canon.PrTensor.Presentation

/-!
# Natural spans as natural isomorphisms of composition functors

`PrTensor.BrTensPresentation.IsNaturalSpan α β γ F Fm` is read in homotopy categories: it gives
objects of the homotopy category of the witnesses with isomorphisms from their three images to
the members of `F`, and lifts of the three members of `Fm`. When a functor `G` on pairs
composes witnesses, that is `(hoCat.map α, hoCat.map β)` followed by `G` is `hoCat.map γ`, it
follows that `G` of the first two members is isomorphic to the third, naturally.

* `BraidedDualizability.Reading.SpanReading`, `nonempty_spanReading`
* `BraidedDualizability.Reading.SpanReading.composeIso`, `composeIso_natural`
-/

noncomputable section

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor.BrTensPresentation (IsNaturalSpan)

namespace BraidedDualizability.Reading

variable {m : ℕ} {P A B C : NUpleSimplicialSpace.{v} (m + 1)} (α : P ⟶ A) (β : P ⟶ B) (γ : P ⟶ C)
  {T : Type*} {S : T → T → Type*} (F : T → A.Obj × B.Obj × C.Obj)
  (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
    (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj)

/-- A natural span, in homotopy categories: witnesses, identifications of their images with the
members of the family, and lifts of the arrows of the family. -/
structure SpanReading where
  /-- The witness of an index. -/
  witness : T → hoCat P
  /-- The identification of its first image. -/
  first : ∀ τ, (hoCat.map α).obj (witness τ) ≅ hoCat.mk (F τ).1
  /-- The identification of its second image. -/
  second : ∀ τ, (hoCat.map β).obj (witness τ) ≅ hoCat.mk (F τ).2.1
  /-- The identification of its third image. -/
  third : ∀ τ, (hoCat.map γ).obj (witness τ) ≅ hoCat.mk (F τ).2.2
  /-- The arrows of the family are images of one arrow of witnesses. -/
  exists_lift : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : witness τ ⟶ witness τ',
    (hoCat.map α).map u ≫ (first τ').hom = (first τ).hom ≫ hoCat.homMk (Fm s).1 ∧
    (hoCat.map β).map u ≫ (second τ').hom = (second τ).hom ≫ hoCat.homMk (Fm s).2.1 ∧
    (hoCat.map γ).map u ≫ (third τ').hom = (third τ).hom ≫ hoCat.homMk (Fm s).2.2

variable {α β γ F Fm}

/-- A natural span has a reading in homotopy categories. -/
theorem nonempty_spanReading (h : IsNaturalSpan α β γ F Fm) :
    Nonempty (SpanReading α β γ F Fm) := by
  obtain ⟨t, a, b, c, hinv, hnat⟩ := h
  refine ⟨fun τ => hoCat.mk (t τ),
    fun τ => @asIso _ _ _ _ (hoCat.homMk (a τ))
      (isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).1),
    fun τ => @asIso _ _ _ _ (hoCat.homMk (b τ))
      (isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).2.1),
    fun τ => @asIso _ _ _ _ (hoCat.homMk (c τ))
      (isIso_hoCat_homMk_of_isInvertibleArrow (hinv τ).2.2),
    fun {τ τ'} s => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := hnat s
  exact ⟨hoCat.homMk u,
    (congrArg (· ≫ _) (hoCat.map_map_homMk _ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₁),
    (congrArg (· ≫ _) (hoCat.map_map_homMk _ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₂),
    (congrArg (· ≫ _) (hoCat.map_map_homMk _ u)).trans
      (hoCat_homMk_comp_eq_of_isCommutingSquare h₃)⟩

namespace SpanReading

variable (R : SpanReading α β γ F Fm) {G : hoCat A × hoCat B ⥤ hoCat C}
  (κ : Functor.prod' (hoCat.map α) (hoCat.map β) ⋙ G ≅ hoCat.map γ)

/-- A composition functor carries the first two members of an index to the third, up to the
isomorphism given by its witness. -/
def composeIso (τ : T) :
    G.obj (hoCat.mk (F τ).1, hoCat.mk (F τ).2.1) ≅ hoCat.mk (F τ).2.2 :=
  G.mapIso ((R.first τ).symm.prod (R.second τ).symm) ≪≫ κ.app (R.witness τ) ≪≫ R.third τ

/-- These isomorphisms are natural in the arrows of the family. -/
theorem composeIso_natural {τ τ' : T} (s : S τ τ') :
    G.map (Prod.mkHom (hoCat.homMk (Fm s).1) (hoCat.homMk (Fm s).2.1)) ≫
        (R.composeIso κ τ').hom =
      (R.composeIso κ τ).hom ≫ hoCat.homMk (Fm s).2.2 := by
  obtain ⟨u, h₁, h₂, h₃⟩ := R.exists_lift s
  have e : G.map (Prod.mkHom (hoCat.homMk (Fm s).1) (hoCat.homMk (Fm s).2.1)) ≫
      G.map ((R.first τ').symm.prod (R.second τ').symm).hom =
      G.map ((R.first τ).symm.prod (R.second τ).symm).hom ≫
        G.map ((Functor.prod' (hoCat.map α) (hoCat.map β)).map u) := by
    rw [← G.map_comp, ← G.map_comp]
    refine congrArg G.map (Prod.ext ?_ ?_)
    · show hoCat.homMk (Fm s).1 ≫ (R.first τ').inv = (R.first τ).inv ≫ (hoCat.map α).map u
      rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
    · show hoCat.homMk (Fm s).2.1 ≫ (R.second τ').inv = (R.second τ).inv ≫ (hoCat.map β).map u
      rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  have hκ := κ.hom.naturality u
  simp only [composeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [reassoc_of% e]
  simp only [Functor.comp_map] at hκ
  rw [reassoc_of% hκ, h₃]

end SpanReading

end BraidedDualizability.Reading

end
