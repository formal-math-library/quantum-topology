import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreFlips

/-!
# The swallowtails on the evaluation

In the bicategory presented by the relations of precoherent data, with pastings of cusps between
powers of the circle shuffles, a pasting from the evaluation to itself is the identity, so the
swallowtails on the evaluation hold.

## Main results

* `Bord2.Oriented.Pre.pasting_evHom_eq_id`.
* `Bord2.Oriented.Pre.swallowtailEv`, `Bord2.Oriented.Pre.swallowtailEvRev`.
-/

namespace Canon.Bord2.Oriented.Pre

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

variable (hcoh : CuspCoherence)

include hcoh in
/-- A pasting from the evaluation to itself is the identity. -/
theorem pasting_evHom_eq_id {τ : evHom ⟶ evHom} (hτ : IsPastingOf cusps τ) : τ = 𝟙 evHom := by
  refine eq_of_unit_comp_whiskerLeft coevAdj ?_
  let χ : circle ≅ endoPow circle 1 := (Bicategory.leftUnitor circle).symm
  have hχ : IsPastingIso cusps χ := (isPastingIso_cohIso (.idComp circle)).symm
  obtain ⟨_, σ, hσ, e⟩ := hcoh _ (hχ.inv.comp ((hτ.whiskerLeft coevHom).comp hχ.hom))
  rw [eqToHom_refl, Category.comp_id, isShuffle_one_hom hσ] at e
  rw [show coevHom ◁ τ = 𝟙 circle by simpa using χ.hom ≫= e =≫ χ.inv,
    Bicategory.whiskerLeft_id]

include hcoh in
set_option maxHeartbeats 1600000 in
-- The swallowtails are long pastings.
/-- The swallowtail on the evaluation. -/
theorem swallowtailEv : data.elbowCells.swallowtailEv = 𝟙 evHom := by
  refine pasting_evHom_eq_id hcoh ?_
  simp only [ElbowCells.swallowtailEv, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Free.tensorIso_hom, Free.tensorIso_inv, comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Category.assoc]
  repeat' first
    | refine (IsPastingIso.tensor ?_ ?_).hom
    | refine (IsPastingIso.tensor ?_ ?_).inv
    | exact IsPastingIso.refl _
    | with_reducible exact isPastingOf_cusps.1.2
    | with_reducible exact isPastingOf_cusps.2.2.2.1
    | constructor

include hcoh in
set_option maxHeartbeats 1600000 in
-- The swallowtails are long pastings.
/-- The reversed swallowtail on the evaluation. -/
theorem swallowtailEvRev : data.elbowCells.swallowtailEvRev = 𝟙 evHom := by
  refine pasting_evHom_eq_id hcoh ?_
  simp only [ElbowCells.swallowtailEvRev, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Free.tensorIso_hom, Free.tensorIso_inv, comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Category.assoc]
  repeat' first
    | refine (IsPastingIso.tensor ?_ ?_).hom
    | refine (IsPastingIso.tensor ?_ ?_).inv
    | exact IsPastingIso.refl _
    | with_reducible exact isPastingOf_cusps.1.1
    | with_reducible exact isPastingOf_cusps.2.2.2.2
    | constructor

end Canon.Bord2.Oriented.Pre
