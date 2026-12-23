import Canon.PrTensor.Presentation.Proofs.Model4.Colour.GridComparisons
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridHom

/-!
# Morphisms of grids from morphisms at the single colours

Given morphisms of the restrictions of two Morita grids to each single colour, there is a morphism
of the grids with the given morphisms of planes at the single colours: the morphisms at all
subsets are products and their comparisons are the coherent ones.

## Main results

* `BraidedDualizability.BrTensModel.exists_gridHom`: the morphism.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel
open TensModel.LevelHom (BelowBound)

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {L L' : GridData k m P Q}

open GridComparison in
/-- The comparison of unit cells and the comparison on the empty colour, from a morphism on one
colour. -/
theorem exists_empty_gridComparisons {φ : ColourMap 1 m}
    (F : GridHom (L.pullback φ OrderHom.id OrderHom.id) (L'.pullback φ OrderHom.id OrderHom.id))
    (hE : IsColourEmpty (φ.toFun fun _ ↦ false))
    (hom : ∀ S, PlaneHom (L.plane S) (L'.plane S))
    (h : HEq (hom (φ.toFun fun _ ↦ false)) (F.hom fun _ ↦ false)) :
    ∃ o : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j), (L'.one hE).cell i j h p q g ≅
        ((hom (φ.toFun fun _ ↦ false)).box g h).obj ((L.one hE).cell i j h p q g),
      (∀ {p q : Q} (g : p ≤ q) {i j l : P} (h : i ≤ j) (h' : j ≤ l),
        (((L'.one hE).row p q g).compIso h h').hom ≫ (o g (h.trans h')).hom =
          ((L'.plane _).row p q g).mulHom h h' (o g h).hom (o g h').hom ≫
            (((hom _).row p q g).μ h h' _ _).hom ≫
              ((hom _).box g (h.trans h')).map (((L.one hE).row p q g).compIso h h').hom) ∧
      (∀ {p q : Q} (g : p ≤ q) (i : P),
        (((L'.one hE).row p q g).unitIso i).hom ≫ (o g le_rfl).hom =
          (((hom _).row p q g).ε i).hom ≫
            ((hom _).box g le_rfl).map (((L.one hE).row p q g).unitIso i).hom) ∧
      (∀ {p q r : Q} (g : p ≤ q) (g' : q ≤ r) {i j : P} (h : i ≤ j),
        ((L'.one hE).vcompIso g g' h).hom ≫ (o (g.trans g') h).hom =
          ((L'.plane _).vprod g g').map h (o g h).hom (o g' h).hom ≫
            ((hom _).vμ g g' h _ _).hom ≫
              ((hom _).box (g.trans g') h).map ((L.one hE).vcompIso g g' h).hom) ∧
      (∀ (p : Q) {i j : P} (h : i ≤ j),
        ((L'.one hE).vunitIso p h).hom ≫ (o le_rfl h).hom =
          ((hom _).vε p h).hom ≫ ((hom _).box le_rfl h).map ((L.one hE).vunitIso p h).hom) ∧
      ∃ e : GridComparison hom (hE.sum _),
        RespectsUnit (o := o) e ∧ RespectsSymm e e ∧ RespectsAssoc e e e e := by
  unfold RespectsUnit RespectsSymm RespectsAssoc LevelHom.Comparison.RespectsUnit
    LevelHom.Comparison.RespectsSymm LevelHom.Comparison.RespectsAssoc GridComparison rowView
  unfold rowHom
  generalize hom (φ.toFun fun _ ↦ false) = H at h ⊢
  obtain rfl := eq_of_heq h
  have e₀ : IsColourEmpty fun _ : Fin 1 ↦ false := fun _ ↦ rfl
  let s := e₀.sum fun _ ↦ false
  exact ⟨fun {_ _} g {_ _} h ↦ F.oneIso e₀ g h,
    fun {_ _} g {_ _ _} h h' ↦ F.oneIso_comp e₀ g h h',
    fun {_ _} g i ↦ F.oneIso_unit e₀ g i, fun {_ _ _} g g' {_ _} h ↦ F.oneIso_vcomp e₀ g g' h,
    fun p {_ _} h ↦ F.oneIso_vunit e₀ p h,
    { row := fun p q g ↦
        { iso := fun h X Y ↦ F.ν s g h X Y
          iso_naturality := fun {_ _} h {_ _} f {_ _} f' ↦ F.ν_naturality s g h f f'
          iso_comp := fun h h' ↦ F.ν_comp s g h h'
          iso_unit := fun i ↦ F.ν_unit s g i }
      iso_vcomp := fun {_ _ _} g g' {_ _} h X Y X' Y' ↦ F.ν_vcomp s g g' h X Y X' Y'
      iso_vunit := fun p {_ _} h ↦ F.ν_vunit s p h },
    fun p q g _ _ h X ↦ F.ν_υ e₀ s g h X, fun p q g _ _ h X Y ↦ F.ν_σ s s g h X Y,
    fun p q g _ _ h X Y Z ↦ F.ν_α s s s s g h X Y Z⟩

open GridComparison in
/-- Morphisms of grids on the single colours come from one on all colours. -/
theorem exists_gridHom (hL : L.IsMorita) (hL' : L'.IsMorita)
    (φ : Fin m → ColourMap 1 m) (hφ : IsSingleColour fun a ↦ (φ a).toFun fun _ ↦ true)
    (F : ∀ a, GridHom (L.pullback (φ a) OrderHom.id OrderHom.id)
      (L'.pullback (φ a) OrderHom.id OrderHom.id))
    (a₀ : Fin m) :
    ∃ G : GridHom L L', ∀ a,
      HEq (G.hom ((φ a).toFun fun _ ↦ true)) ((F a).hom fun _ ↦ true) := by
  classical
  let E : Fin m → Bool := (φ a₀).toFun fun _ ↦ false
  have hE : IsColourEmpty E := (φ a₀).map_empty fun _ ↦ rfl
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ∀ a, PlaneHom (L.plane ((φ a).toFun fun _ ↦ true))
      (L'.plane ((φ a).toFun fun _ ↦ true)), ∀ a, HEq (F₁ a) ((F a).hom fun _ ↦ true) :=
    ⟨fun a ↦ cast (congrArg₂ PlaneHom (Plane.restrict_id _) (Plane.restrict_id _))
      ((F a).hom fun _ ↦ true), fun _ ↦ cast_heq _ _⟩
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : PlaneHom (L.plane E) (L'.plane E),
      HEq F₀ ((F a₀).hom fun _ ↦ false) :=
    ⟨cast (congrArg₂ PlaneHom (Plane.restrict_id _) (Plane.restrict_id _))
      ((F a₀).hom fun _ ↦ false), cast_heq _ _⟩
  obtain ⟨hom, hsingle, hhom, hprod⟩ := exists_planeHom_products hφ hL hL' hE F₁ F₀
  obtain ⟨o, o_comp, o_unit, o_vcomp, o_vunit, e₀, hu₀, hσ₀, hα₀⟩ :=
    exists_empty_gridComparisons (F a₀) hE hom ((heq_of_eq hhom).trans hF₀)
  choose u hu using fun S (s : IsColourSum E S S) ↦
    exists_respectsUnit (o := o) hL s o_comp o_unit o_vcomp o_vunit
  have htop : ∀ (b : Fin m) {S' S : Fin m → Bool}
      (s : IsColourSum ((φ b).toFun fun _ ↦ true) S' S), BelowBound b.1 S' →
      Nonempty (GridComparison hom s) := fun b {S' S} s hS' ↦ by
    by_cases h : IsColourEmpty S'
    · obtain rfl : S' = E := funext fun x ↦ (h x).trans (hE x).symm
      obtain rfl := ((hE.sum _).symm).total_unique s
      exact ⟨(u _ (hE.sum _)).symm _⟩
    · exact hprod b S' S s hS' h
  obtain ⟨ν, hσ, hα, hυ⟩ := exists_gridComparisons hφ hL (fun {S} s ↦ u S s)
    (fun {S} s ↦ hu S s) e₀ hu₀ hσ₀ hα₀ (fun b {S' S} s h ↦ (htop b s h).some) m
  have hm : ∀ S : Fin m → Bool, BelowBound m S := fun S x _ ↦ x.2
  have eqE : ∀ {S}, IsColourEmpty S → S = E := fun h ↦ funext fun x ↦ (h x).trans (hE x).symm
  let oneIso : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {p q : Q} (g : p ≤ q) {i j : P}
      (h : i ≤ j), (L'.one hS).cell i j h p q g ≅
        ((hom S).box g h).obj ((L.one hS).cell i j h p q g) :=
    fun {S} hS {p q} g {i j} h ↦ by
      obtain rfl := eqE hS
      exact o g h
  refine ⟨{
    hom := hom
    ν := fun {_ _ _} s {p q} g {_ _} h X Y ↦ ((ν s (hm _)).row p q g).iso h X Y
    oneIso := oneIso
    ν_naturality := fun {_ _ _} s {p q} g {_ _} h {_ _} f {_ _} f' ↦
      ((ν s (hm _)).row p q g).iso_naturality h f f'
    ν_comp := fun {_ _ _} s {p q} g {_ _ _} h h' ↦ ((ν s (hm _)).row p q g).iso_comp h h'
    ν_unit := fun {_ _ _} s {p q} g i ↦ ((ν s (hm _)).row p q g).iso_unit i
    ν_vcomp := fun {_ _ _} s {_ _ _} g g' {_ _} h ↦ (ν s (hm _)).iso_vcomp g g' h
    ν_vunit := fun {_ _ _} s p {_ _} h ↦ (ν s (hm _)).iso_vunit p h
    oneIso_comp := fun {S} hS {p q} g {i j l} h h' ↦ by obtain rfl := eqE hS; exact o_comp g h h'
    oneIso_unit := fun {S} hS {p q} g i ↦ by obtain rfl := eqE hS; exact o_unit g i
    oneIso_vcomp := fun {S} hS {p q r} g g' {i j} h ↦ by
      obtain rfl := eqE hS; exact o_vcomp g g' h
    oneIso_vunit := fun {S} hS p {i j} h ↦ by obtain rfl := eqE hS; exact o_vunit p h
    ν_α := fun {_ _ _ _ _ _} h₁ h₂ h₃ h₄ {p q} g {_ _} h ↦
      hα h₁ h₂ h₃ h₄ (hm _) (hm _) (hm _) p q g h
    ν_σ := fun {_ _ _} h₁ h₂ {p q} g {_ _} h ↦ hσ h₁ h₂ (hm _) p q g h
    ν_υ := fun {E' S} hE' s {p q} g {i j} h ↦ by
      obtain rfl := eqE hE'; exact hυ s (hm _) p q g h },
    fun a ↦ (heq_of_eq (hsingle a)).trans (hF₁ a)⟩

end BraidedDualizability.BrTensModel

end
