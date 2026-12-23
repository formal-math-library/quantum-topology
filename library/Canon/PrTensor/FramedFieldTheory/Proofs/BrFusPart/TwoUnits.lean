/-
Units and counits of the adjoints of labelled 2-morphisms of BrFus inside BrTens.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Detection
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.ThreeCells.AdjointCells
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.TwoCells

/-!
# Units and counits of adjoints of labelled 2-morphisms of BrFus

In a space presented as `BrTens` a labelled 2-morphism of `BrFus` has adjoints of `BrFus` whose
units and counits are classes of 3-morphisms with adjoint cells: the standard unit and counit are
3-morphisms of `BrFus` followed by equivalences, and the adjunction corrects the counit by an
invertible 3-morphism alone.

## Main results

* `BraidedDualizability.FFT.HasAdjointLabels`: every functor of a 2-morphism has adjoint cells.
* `BraidedDualizability.FFT.exists_adjunctions_two_units_of_isBrFus`: the adjunctions.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorems 5.16 and 5.21.
-/

noncomputable section

universe u v w w' u'

namespace BraidedDualizability.FFT

open CategoryTheory Bicategory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open PrTensor Reading RigidField ThreeCells

/-- An invertible zigzag corrects the counit: with the given unit it makes an adjunction. -/
theorem exists_adjunction_with_unit {B : Type u'} [Bicategory.{w, w'} B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) [IsIso (zigzag η ε)]
    (hη : ∀ j : g ⟶ g, η ≫ f ◁ j = η → IsIso j) :
    ∃ adj : f ⊣ g, adj.unit = η ∧ adj.counit = g ◁ inv (zigzag η ε) ≫ ε := by
  let ε' : g ≫ f ⟶ 𝟙 b := g ◁ inv (zigzag η ε) ≫ ε
  have hz : zigzag η ε' = 𝟙 f := by
    calc zigzag η ε'
        = 𝟙 f ⊗≫ (η ▷ f ≫ (f ≫ g) ◁ inv (zigzag η ε)) ⊗≫ f ◁ ε ⊗≫ 𝟙 f := by
          simp only [zigzag, ε']; bicategory
      _ = inv (zigzag η ε) ≫ zigzag η ε := by
          rw [← whisker_exchange]; simp only [zigzag]; bicategory
      _ = 𝟙 f := IsIso.inv_hom_id _
  have hs₀ : η ≫ f ◁ cozigzag η ε' = η := by
    calc η ≫ f ◁ cozigzag η ε'
        = 𝟙 _ ⊗≫ (η ▷ 𝟙 a ≫ (f ≫ g) ◁ η) ⊗≫ f ◁ ε' ▷ g ⊗≫ 𝟙 _ := by
          simp only [cozigzag]; bicategory
      _ = η ≫ zigzag η ε' ▷ g := by
          rw [← whisker_exchange]; simp only [zigzag]; bicategory
      _ = η := by simp [hz]
  have hs : cozigzag η ε' = 𝟙 g := by
    have := hη _ hs₀
    rw [← cancel_mono (cozigzag η ε'), Category.id_comp]
    calc cozigzag η ε' ≫ cozigzag η ε'
        = 𝟙 g ⊗≫ g ◁ η ⊗≫ (ε' ▷ g ≫ 𝟙 b ◁ cozigzag η ε') ⊗≫ 𝟙 g := by
          simp only [cozigzag]; bicategory
      _ = 𝟙 g ⊗≫ g ◁ (η ≫ f ◁ cozigzag η ε') ⊗≫ ε' ▷ g ⊗≫ 𝟙 g := by
          rw [← whisker_exchange]; bicategory
      _ = cozigzag η ε' := by rw [hs₀]; simp only [cozigzag]; bicategory
  exact ⟨{ unit := η, counit := ε'
           left_triangle := by
            calc leftZigzag η ε' = (λ_ f).hom ≫ zigzag η ε' ≫ (ρ_ f).inv := by
                  simp only [zigzag]; bicategory
              _ = (λ_ f).hom ≫ (ρ_ f).inv := by rw [hz, Category.id_comp]
           right_triangle := by
            calc rightZigzag η ε' = (ρ_ g).hom ≫ cozigzag η ε' ≫ (λ_ g).inv := by
                  simp only [cozigzag]; bicategory
              _ = (ρ_ g).hom ≫ (λ_ g).inv := by rw [hs, Category.id_comp] }, rfl, rfl⟩

variable {k : Type u} [Field k]

section Predicate

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {X Y : S.Obj} {B : Type u'} [Bicategory.{w, w'} B]
  {K : Comparison (isComplete_oneHom P X Y) B} {i j : (twoLabels P X Y).Bicat K}
  {p q r : i ⟶ j}

/-- Every functor whose class is a given 2-morphism has adjoint cells. -/
def HasAdjointLabels (φ : p ⟶ q) : Prop :=
  ∀ F : S.Three (twoOf P K p) (twoOf P K q), threeMor P K F = φ →
    HasAdjointCells _ (threeCell P F)

/-- It is enough that one functor of the class has adjoint cells. -/
theorem hasAdjointLabels_threeMor {F : S.Three (twoOf P K p) (twoOf P K q)}
    (h : HasAdjointCells _ (threeCell P F)) : HasAdjointLabels (threeMor P K F) := fun G e => by
  obtain ⟨i⟩ := (TwoCells.threeMor_eq_iff F G).1 e.symm
  exact hasAdjointCells_threeCell_iso P i h

/-- Composites keep the property. -/
theorem HasAdjointLabels.comp {φ : p ⟶ q} {ψ : q ⟶ r} (hφ : HasAdjointLabels φ)
    (hψ : HasAdjointLabels ψ) : HasAdjointLabels (φ ≫ ψ) := by
  obtain ⟨F, rfl⟩ := TwoCells.exists_threeMor_eq φ
  obtain ⟨G, rfl⟩ := TwoCells.exists_threeMor_eq ψ
  rw [TwoCells.threeMor_comp]
  exact hasAdjointLabels_threeMor (hasAdjointCells_threeCell_comp P F G (hφ F rfl) (hψ G rfl))

/-- Invertible 2-morphisms have the property. -/
theorem hasAdjointLabels_of_isIso (φ : p ⟶ q) [IsIso φ] : HasAdjointLabels φ := fun F hF => by
  obtain ⟨G, hG⟩ := TwoCells.exists_threeMor_eq (inv φ)
  obtain ⟨i⟩ := (TwoCells.threeMor_eq_iff (f := p) (g := p)
    ⟨F.1 ≫ G.1, S.three_comp F.2 G.2⟩
    ⟨𝟙 (twoOf P K p).1, S.three_id (twoOf P K p).2⟩).1
      (by rw [← TwoCells.threeMor_comp, hF, hG, IsIso.hom_inv_id, TwoCells.threeMor_id])
  obtain ⟨i'⟩ := (TwoCells.threeMor_eq_iff (f := q) (g := q)
    ⟨G.1 ≫ F.1, S.three_comp G.2 F.2⟩
    ⟨𝟙 (twoOf P K q).1, S.three_id (twoOf P K q).2⟩).1
      (by rw [← TwoCells.threeMor_comp, hF, hG, IsIso.inv_hom_id, TwoCells.threeMor_id])
  exact hasAdjointCells_threeCell_of_isIso P F G i i'

end Predicate

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {R R' : SubBrTens k} (hR : R.IsRigidBrTens)
  (hR' : R'.IsBrFus) {X Y : (⊤ : SubBrTens k).Obj} {B : Type u'} [Bicategory.{w, w'} B]
  (K : Comparison (isComplete_oneHom P X Y) B)

include hR hR'

/-- An adjunction of centred bimodule categories in `BrFus` gives an adjunction of their labels
whose unit and counit are classes of functors with adjoint cells. -/
theorem exists_adjunction_of_bimoduleAdjunction [CharZero k] {i j : (twoLabels P X Y).Bicat K}
    {f : i ⟶ j} {g : j ⟶ i} {hX : R'.obj X.1} {hY : R'.obj Y.1}
    {hi : R'.one i.val.1} {hj : R'.one j.val.1} {hf : R'.two (twoOf P K f).1}
    {hg : R'.two (twoOf P K g).1}
    (adj : BimoduleAdjunction R' (X := ⟨X.1, hX⟩) (Y := ⟨Y.1, hY⟩) (C := ⟨i.val.1, hi⟩)
      (D := ⟨j.val.1, hj⟩) ⟨(twoOf P K f).1, hf⟩ ⟨(twoOf P K g).1, hg⟩) :
    ∃ a : f ⊣ g, HasAdjointLabels a.unit ∧ HasAdjointLabels a.counit := by
  obtain ⟨⟨_, -, ⟨adj₀⟩⟩, -⟩ := exists_adjunctions_two P K (fun _ => trivial) hR
    (fun _ _ => trivial) (obj_of_isBrFus hR hR' hX) (obj_of_isBrFus hR hR' hY) f
    (two_of_isBrFus hR hR' hf)
  have := IsLeftAdjoint.mk adj₀
  obtain ⟨e, he, -⟩ := exists_equivalence_of_composites adj.compMN (chosen P K f g)
  obtain ⟨d, hd, -⟩ := exists_equivalence_of_composites adj.compNM (chosen P K g f)
  let η : (⊤ : SubBrTens k).Three (twoOf P K (𝟙 i)) (twoOf P K (f ≫ g)) :=
    ⟨adj.unit.1 ≫ e.hom, trivial⟩
  let ε : (⊤ : SubBrTens k).Three (twoOf P K (g ≫ f)) (twoOf P K (𝟙 j)) :=
    ⟨d.inv ≫ adj.counit.1, trivial⟩
  have h : IsStandard (standardConstraints P K fun _ => trivial) (threeMor P K η)
      (threeMor P K ε) :=
    ⟨standard_left_zigzag_eq P K (fun _ => trivial) adj he hd (η := η) (ε := ε) rfl rfl,
      standard_right_zigzag_eq P K (fun _ => trivial) adj he hd (η := η) (ε := ε) rfl rfl⟩
  have := h.isIso_zigzag
  obtain ⟨a, hau, hac⟩ :=
    exists_adjunction_with_unit _ (threeMor P K ε) h.isSplitPair.isIso_of_unit
  refine ⟨a, hau.symm ▸ hasAdjointLabels_threeMor ?_,
    hac.symm ▸ (hasAdjointLabels_of_isIso _).comp (hasAdjointLabels_threeMor ?_)⟩
  · exact hasAdjointCells_threeCell_comp P (threeTop adj.unit)
      (N := twoTop (S := R') adj.MN) (Q := twoOf P K (f ≫ g)) ⟨e.hom, trivial⟩
      (hasAdjointCells_threeTop P hR' adj.unit)
      (hasAdjointCells_threeCell_of_isIso P _ ⟨e.inv, trivial⟩ e.unit.symm e.counit)
  · exact hasAdjointCells_threeCell_comp P
      (M := twoOf P K (g ≫ f)) (N := twoTop (S := R') adj.NM) ⟨d.inv, trivial⟩
      (threeTop adj.counit)
      (hasAdjointCells_threeCell_of_isIso P _ ⟨d.hom, trivial⟩ d.counit d.unit.symm)
      (hasAdjointCells_threeTop P hR' adj.counit)

/-- **Labelled 2-morphisms of `BrFus` have adjoints of `BrFus` whose units and counits have
adjoint cells.** -/
theorem exists_adjunctions_two_units_of_isBrFus {i j : (twoLabels P X Y).Bicat K} (f : i ⟶ j)
    (hf : R'.two (twoOf P K f).1) :
    (∃ (g : j ⟶ i) (a : f ⊣ g),
      R'.two (twoOf P K g).1 ∧ HasAdjointLabels a.unit ∧ HasAdjointLabels a.counit) ∧
      ∃ (g : j ⟶ i) (a : g ⊣ f),
        R'.two (twoOf P K g).1 ∧ HasAdjointLabels a.unit ∧ HasAdjointLabels a.counit := by
  have : CharZero k := hR'.1
  have hX := R'.obj_source (R'.one_source hf)
  have hY := R'.obj_target (R'.one_source hf)
  obtain ⟨⟨L, ⟨adjL⟩⟩, N, ⟨adjN⟩⟩ := exists_bimoduleAdjunctions_of_isBrFus hR'
    (X := ⟨X.1, hX⟩) (Y := ⟨Y.1, hY⟩) (C := ⟨i.val.1, R'.one_source hf⟩)
    (D := ⟨j.val.1, R'.one_target hf⟩) ⟨(twoOf P K f).1, hf⟩
  let gN : j ⟶ i := (⟨N.1, trivial⟩ : (⊤ : SubBrTens k).Two j.val i.val)
  let gL : j ⟶ i := (⟨L.1, trivial⟩ : (⊤ : SubBrTens k).Two j.val i.val)
  obtain ⟨a, ha⟩ := exists_adjunction_of_bimoduleAdjunction P hR hR' K (f := f) (g := gN)
    (hf := hf) (hg := N.2) adjN
  obtain ⟨a', ha'⟩ := exists_adjunction_of_bimoduleAdjunction P hR hR' K (f := gL) (g := f)
    (hf := L.2) (hg := hf) adjL
  exact ⟨⟨gN, a, N.2, ha⟩, gL, a', L.2, ha'⟩

end BraidedDualizability.FFT

end
