import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.DualEquivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreOccurrence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedDuality

/-!
# Left adjoints of closed pairings built from births

In the bicategory presented by the relations of precoherent data the coevaluations are left
adjoint to the evaluations in both orders, with units pasted from births, and so are tensor
products and composites of these adjunctions with equivalences. So 2-morphisms between three
strands folded in either way are detected on closed 2-morphisms at births.

## Main definitions

* `Bord2.Oriented.Pre.IsBirth`, `Bord2.Oriented.Pre.IsBirthGood`.
* `Bord2.Oriented.Pre.Ordered`: elbows in both orders with these adjunctions and zigzags.
* `Bord2.Oriented.Pre.Ordered.foldClosing`: a 2-morphism of folds closed by left adjoints.

## Main results

* `Bord2.Oriented.Pre.Ordered.eq_of_value_eq`.
-/

namespace Canon.Bord2.Oriented.Pre

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

/-- The birth of a circle, as the only cell of a closed class. -/
inductive IsBirth : ∀ ⦃f g : (unit : PreFree) ⟶ unit⦄, (f ⟶ g) → Prop
  /-- A circle is born. -/
  | cup : IsBirth (f := 𝟙 unit) (g := circle) (genCell .circleBirth)

/-- Good 2-morphisms for cusps and births. -/
abbrev IsBirthGood {a b : PreFree} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  IsGood cusps IsBirth η

/-- The birth is good. -/
theorem isBirthGood_cup :
    IsBirthGood (f := 𝟙 (unit : PreFree)) (g := circle) (genCell .circleBirth) :=
  IsGood.of_unit fun q => (IsClosedPasting.of IsBirth.cup).whiskerRight q

/-- A 2-morphism from the identity of the unit pasted from births is a power of births. -/
theorem statePow_of_isClosedPasting (hcoh : CuspCoherence) {g : (unit : PreFree) ⟶ unit}
    {u : 𝟙 (unit : PreFree) ⟶ g} (hu : IsClosedPasting cusps IsBirth u) {n : ℕ}
    {ψ : g ≅ endoPow circle n} (hψ : IsPastingIso cusps ψ) :
    u ≫ ψ.hom = statePow birth n := by
  have h := hu.statePow_comp birth exists_iso_endoPow (fun θ hθ => statePow_pasting hcoh θ hθ)
    (fun η hη => by
      cases hη
      refine ⟨0, 1, Iso.refl _, (Bicategory.leftUnitor circle).symm, .refl _,
        (isPastingIso_cohIso (.idComp circle)).symm, ?_⟩
      simp only [statePow, Iso.refl_inv]
      change 𝟙 _ ≫ 𝟙 _ ≫ birth ≫ (MonoidalCategoryStruct.leftUnitor circle).inv =
        (MonoidalCategoryStruct.leftUnitor _).inv ≫ MonoidalCategoryStruct.tensorHom
          (𝟙 (MonoidalCategoryStruct.tensorUnit ((unit : PreFree) ⟶ unit))) birth
      simp [MonoidalCategory.id_tensorHom])
    (φ := Iso.refl (endoPow circle 0)) (.refl _) hψ
  exact (Category.id_comp _).symm.trans ((Category.id_comp _).symm.trans h)

/-- A cell out of a left adjoint is determined by its closing with the unit. -/
theorem eq_of_unit_comp_whiskerLeft {B : Type*} [Bicategory B] {x y : B} {l : x ⟶ y} {r : y ⟶ x}
    (adj : l ⊣ r) {h : y ⟶ x} {s t : r ⟶ h}
    (e : adj.unit ≫ l ◁ s = adj.unit ≫ l ◁ t) : s = t := by
  have key : ∀ s : r ⟶ h, s = (ρ_ r).inv ≫ r ◁ (adj.unit ≫ l ◁ s) ≫ (α_ r l h).inv ≫
      adj.counit ▷ h ≫ (λ_ h).hom := by
    intro s
    symm
    calc _ = 𝟙 _ ⊗≫ r ◁ adj.unit ⊗≫ ((r ≫ l) ◁ s ≫ adj.counit ▷ h) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ s ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; dsimp [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory
  rw [key s, key t, e]

/-- Elbows in both orders, each coevaluation left adjoint to its evaluation by births, and their
zigzags inverted by cusps. -/
structure Ordered (a b : PreFree) where
  /-- The evaluation. -/
  e : tensorObj a b ⟶ unit
  /-- The coevaluation. -/
  c : unit ⟶ tensorObj a b
  /-- The turned evaluation. -/
  e' : tensorObj b a ⟶ unit
  /-- The turned coevaluation. -/
  c' : unit ⟶ tensorObj b a
  /-- The coevaluation is left adjoint to the evaluation. -/
  adj : c ⊣ e
  /-- The turned coevaluation is left adjoint to the turned evaluation. -/
  adj' : c' ⊣ e'
  /-- The unit is pasted from births. -/
  good : IsBirthGood adj.unit
  /-- The turned unit is pasted from births. -/
  good' : IsBirthGood adj'.unit
  /-- The turned zigzag at the first object. -/
  zigzag : zigzagSnd e' c ≅ 𝟙 a
  /-- The turned zigzag at the second object. -/
  zigzag' : zigzagFst e' c ≅ 𝟙 b

namespace Ordered

variable {a b : PreFree} (O : Ordered a b)

/-- The second object with the first as its dual. -/
abbrev dualData : DualData b :=
  ⟨a, O.e', O.c, ⟨O.zigzag'⟩, ⟨O.zigzag⟩⟩

/-- The left adjoint of the folding of the left strands. -/
abbrev unfoldLeft : a ⟶ tensorObj (tensorObj a b) a :=
  (leftUnitor a).inv ≫ tensorHom O.c (𝟙 a)

/-- The left adjoint of the folding of the right strands. -/
abbrev unfoldRight : a ⟶ tensorObj (tensorObj a b) a :=
  ((rightUnitor a).hom ≫ tensorHom (𝟙 a) O.c') ≫ (associator a b a).inv

/-- Unfolding the left strands is left adjoint to folding them. -/
def adjLeft : O.unfoldLeft ⊣ ElbowCells.foldLeft O.e :=
  (Equivalence.invAdjunction (leftUnitor a)).comp
    (BicatAdjunction.tensor O.adj (Bicategory.Adjunction.id a))

/-- Unfolding the right strands is left adjoint to folding them. -/
def adjRight : O.unfoldRight ⊣ ElbowCells.foldRight O.e' :=
  ((Equivalence.homAdjunction (rightUnitor a)).comp
    (BicatAdjunction.tensor (Bicategory.Adjunction.id a) O.adj')).comp
      (Equivalence.invAdjunction (associator a b a))

/-- A fold of three strands, beside a strand, closed by the turned evaluation. -/
abbrev closedFold (f : tensorObj (tensorObj a b) a ⟶ a) :
    tensorObj b (tensorObj (tensorObj a b) a) ⟶ unit :=
  tensorHom (𝟙 b) f ≫ O.e'

/-- The left adjoint of a closed fold. -/
def adjClosed {L : a ⟶ tensorObj (tensorObj a b) a} {f : tensorObj (tensorObj a b) a ⟶ a}
    (A : L ⊣ f) : O.c' ≫ tensorHom (𝟙 b) L ⊣ O.closedFold f :=
  O.adj'.comp (BicatAdjunction.tensor (Bicategory.Adjunction.id b) A)

/-- A 2-morphism of folds closed by left adjoints. -/
abbrev foldClosing (L : a ⟶ tensorObj (tensorObj a b) a)
    {f g : tensorObj (tensorObj a b) a ⟶ a} (x : f ⟶ g) :
    (O.c' ≫ tensorHom (𝟙 b) L) ≫ O.closedFold f ⟶
      (O.c' ≫ tensorHom (𝟙 b) L) ≫ O.closedFold g :=
  (O.c' ≫ tensorHom (𝟙 b) L) ◁ (tensorHom₂ (𝟙 (𝟙 b)) x ▷ O.e')

/-- Closing unfolded and folded left strands is pasted from births. -/
theorem good_adjClosed_adjLeft : IsBirthGood (O.adjClosed O.adjLeft).unit := by
  simp only [adjClosed, adjLeft, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    BicatAdjunction.tensor,
    Pseudofunctor.mapAdjunction, BicatAdjunction.prod, Bicategory.Adjunction.id, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  repeat' first
    | exact O.good
    | exact O.good'
    | with_reducible apply IsGood.comp
    | with_reducible apply IsGood.whiskerLeft
    | with_reducible apply IsGood.whiskerRight
    | with_reducible apply IsGood.tensor
    | apply IsGood.pasting
    | constructor

/-- Closing unfolded and folded right strands is pasted from births. -/
theorem good_adjClosed_adjRight : IsBirthGood (O.adjClosed O.adjRight).unit := by
  simp only [adjClosed, adjRight, Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit,
    BicatAdjunction.tensor,
    Pseudofunctor.mapAdjunction, BicatAdjunction.prod, Bicategory.Adjunction.id, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  repeat' first
    | exact O.good
    | exact O.good'
    | with_reducible apply IsGood.comp
    | with_reducible apply IsGood.whiskerLeft
    | with_reducible apply IsGood.whiskerRight
    | with_reducible apply IsGood.tensor
    | apply IsGood.pasting
    | constructor

/-- 2-morphisms out of a fold with a left adjoint by births agree when their closings have one
value. -/
theorem eq_of_value_eq (hcoh : CuspCoherence) {L : a ⟶ tensorObj (tensorObj a b) a}
    {f g : tensorObj (tensorObj a b) a ⟶ a} (A : L ⊣ f)
    (hA : IsBirthGood (O.adjClosed A).unit) {x y : f ⟶ g}
    {φ : (O.c' ≫ tensorHom (𝟙 b) L) ≫ O.closedFold f ≅ endoPow circle 2}
    {ψ : (O.c' ≫ tensorHom (𝟙 b) L) ≫ O.closedFold g ≅ endoPow circle 1}
    (hφ : IsPastingIso cusps φ)
    (h : value (O.foldClosing L x) φ ψ = value (O.foldClosing L y) φ ψ) : x = y := by
  have hu : (O.adjClosed A).unit = statePow birth 2 ≫ φ.inv :=
    (Iso.eq_comp_inv φ).2 (statePow_of_isClosedPasting hcoh hA.isClosedPasting hφ)
  have e : tensorHom₂ (𝟙 (𝟙 b)) x ▷ O.e' = tensorHom₂ (𝟙 (𝟙 b)) y ▷ O.e' := by
    refine eq_of_unit_comp_whiskerLeft (O.adjClosed A) ?_
    rw [hu, ← cancel_mono ψ.hom]
    simpa [value, foldClosing] using h
  have : (O.dualData.evFunctor (tensorObj (tensorObj a b) a)).Faithful :=
    CategoryTheory.Functor.Faithful.of_comp_iso (O.dualData.evCoevIso _)
  exact (O.dualData.evFunctor (tensorObj (tensorObj a b) a)).map_injective e

end Ordered

end Canon.Bord2.Oriented.Pre
