/-
The obstruction theory of braided G-crossed extensions: the proof.
-/
import Canon.Lemmas.CategoricalGroup.LiftTheorems
import Canon.Lemmas.FurtherTheory.CrossedTwist.Torsor
import Canon.Lemmas.FurtherTheory.FourthInvariant.KInvariant
import Canon.Lemmas.GroupCohomology.CircleUnits
import Canon.Lemmas.TensorCat.DoubleCentralizerBraided
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.InvertibleAut
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.PicardNerve
import Canon.Lemmas.TensorCat.Picard.PicardComparison
import Canon.TensorCat.Picard.LiftedExtension.Statements

/-!
# Obstruction theory for braided G-crossed extensions: proof

* `TensorCat.braidedGCrossedExtension_obstructions_proved`: lifts of `ρ : G → Aut^br(C)` are
  governed by `H³` and `H²` with values in the invertible objects, and the braided `G`-crossed
  extensions with a given lift by `H⁴` and `H³` with values in `ℂ^×`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup FurtherTheory.FourthInvariant

open scoped Topology

/-- **Obstruction theory for braided `G`-crossed extensions.**

Route: as in Etingof, Nikshych and Ostrik, Fusion categories and homotopy theory, from which the
source takes the theorem. `Aut^br(C)` is compared with the Picard categorical group through
alpha-induction (`TensorCat.exists_picardComparison_monoidal`,
`TensorCat.isEquivalence_picardComparison`) and a lift is realised by invertible module categories
and their products (`TensorCat.exists_picardPresentation`). The automorphisms of the unit of
`Aut^br(C)` are the invertible objects of `C` (`TensorCat.exists_units_mulEquiv_aut_unit`), and the
third homotopy group of the Picard nerve is `ℂˣ` (`TensorCat.nonempty_pi_three_picard_mulEquiv`), in
which cohomology is that in the circle (`TensorCat.nonempty_groupCohomology_circle_iso_units`). The
pentagon defect of the products over the whole nerve of `Aut^br(C)` becomes a coboundary over the
nerve of the Picard 2-group, so its class is `k₄`
(`FurtherTheory.FourthInvariant.AutSectors.isFourthKInvariant`), whose pullback is the fourth
obstruction (`FurtherTheory.FourthInvariant.exists_kInvariant_obstructions`); exact associators glue
to an extension with that lift, and two such extensions differ by a three-cocycle
(`FurtherTheory.CrossedTwist.exists_addTorsor_isTwist`). Conversely the components of an extension
are invertible modules that realise its lift
(`TensorCat.GradedExtension.CentralStructure.isInvertible_componentModule`). Departures:
non-degeneracy is used as triviality of the Müger centre
(`TensorCat.isNondegenerate_iff_hasTrivialMugerCenter`); the crossed structure of a glued extension
is rebuilt from half-braidings with the trivial component by uniqueness of crossings, and the lifts
are classified by two theorems on all categorical groups
(`CategoryTheory.IsCategoricalGroup.nonempty_lift_iff_obstructionClass_eq_zero`,
`CategoryTheory.IsCategoricalGroup.exists_addTorsor_isTwist`) in place of the classification by
Baez and Lauda that the source cites. -/
theorem braidedGCrossedExtension_obstructions_proved (C : FinTensorCat.{0, 0, 1} ℂ)
    [BraidedCategory C.carrier] [IsFusion ℂ C.carrier] (hN : IsNondegenerate ℂ C.carrier)
    (G : Type 1) [Group G] [Finite G] :
    ∃ hC : HasTrivialMugerCenter C.carrier,
    (Finite (InvertibleClasses C.carrier) ∧ (∀ a b : InvertibleClasses C.carrier, a * b = b * a) ∧
      ∃ Φ : InvertibleClasses C.carrier ≃* Aut (𝟙_ (BraidedAutGroupoid ℂ C.carrier)),
        (∀ (a : InvertibleClasses C.carrier) (x : C.carrier), toSkeleton x = a → ∀ X : C.carrier,
          ((Φ a).hom.iso.hom.hom.hom.app X : X ⟶ X) ▷ x = (β_ X x).hom ≫ (β_ x X).hom) ∧
        ∀ (F : BraidedAutGroupoid ℂ C.carrier) (a b : InvertibleClasses C.carrier) (x : C.carrier),
          toSkeleton x = a → toSkeleton (F.of.obj.toFunctor.obj x) = b →
            (unitAutModule (BraidedAutGroupoid ℂ C.carrier)).ρ (toSkeleton F)
              (Additive.ofMul (Φ a)) = Additive.ofMul (Φ b)) ∧
    ((∃ (P : Type 2) (_ : Category.{2} P) (_ : MonoidalCategory P),
        Nonempty (PicardPresentation ℂ C hC P)) ∧
      (∀ (P : Type 2) [Category.{2} P] [MonoidalCategory P] (_ : PicardPresentation ℂ C hC P),
        ∃ e : P ≌ BraidedAutGroupoid ℂ C.carrier, Nonempty e.functor.Monoidal) ∧
      Nonempty (π_ 3 (SSet.toTop.obj (picardSSet C hC))
        (SSet.realizationPoint (picardVertex C hC)) ≃* ℂˣ)) ∧
    (∀ n, 1 ≤ n → Nonempty
      (groupCohomology (Rep.trivial (ULift.{1} ℤ) G (ULift.{1} (Additive Circle))) n ≅
        groupCohomology (trivialUnitsModule.{0, 1} ℂ G) n)) ∧
    ∃ κ : classifyingCohomology (BraidedAutGroupoid ℂ C.carrier) (Additive ℂˣ) 4,
      (∀ κ', IsFourthKInvariant C κ' ↔ κ' = κ) ∧
    ∀ ρ : G →* Skeleton (BraidedAutGroupoid ℂ C.carrier),
      ((Nonempty (Lift ρ) ↔ obstructionClass ρ = 0) ∧
        (obstructionClass ρ = 0 →
          ∃ T : AddTorsor
              (groupCohomology (Rep.res ρ (unitAutModule (BraidedAutGroupoid ℂ C.carrier))) 2)
              (LiftClass ρ),
            ∀ (x : groupCohomology
                (Rep.res ρ (unitAutModule (BraidedAutGroupoid ℂ C.carrier))) 2)
              (F F' : Lift ρ),
              T.vadd x (LiftClass.mk F) = LiftClass.mk F' ↔ Lift.IsTwist x F F')) ∧
      ∀ L : Lift ρ,
        (∀ y, IsFourthObstruction L.1 y ↔ y = discreteCohomologyEquiv.{0, 1} (Additive ℂˣ) G 4
            (classifyingCohomology.map L.1 (Additive ℂˣ) 4 κ)) ∧
          (Nonempty (LiftedExtension L.1) ↔ discreteCohomologyEquiv.{0, 1} (Additive ℂˣ) G 4
            (classifyingCohomology.map L.1 (Additive ℂˣ) 4 κ) = 0) ∧
          (discreteCohomologyEquiv.{0, 1} (Additive ℂˣ) G 4
              (classifyingCohomology.map L.1 (Additive ℂˣ) 4 κ) = 0 →
            ∃ T : AddTorsor (groupCohomology (trivialUnitsModule.{0, 1} ℂ G) 3)
                (Quot (LiftedExtension.IsEquivalent (L := L.1))),
              ∀ (c : groupCohomology (trivialUnitsModule.{0, 1} ℂ G) 3)
                (E E' : LiftedExtension L.1),
                T.vadd c (Quot.mk _ E) = Quot.mk _ E' ↔ LiftedExtension.IsTwist c E E') := by
  have hC := (isNondegenerate_iff_hasTrivialMugerCenter ℂ).1 hN
  obtain ⟨κ, hκ, hobs⟩ := exists_kInvariant_obstructions.{0, 1} (C := C) hC
  refine ⟨hC, ?_, ⟨exists_picardPresentation hC, fun P _ _ d => ?_, ?_⟩, ?_, κ, hκ,
    fun ρ => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · obtain ⟨hf, hcomm, Φ, hΦ, hconj⟩ := exists_units_mulEquiv_aut_unit (k := ℂ) hC
    exact ⟨hf, hcomm, Φ, hΦ, fun F a b x ha hb => congrArg Additive.ofMul (hconj F a b x ha hb)⟩
  · have := isEquivalence_picardComparison hC d
    exact ⟨(picardComparison hC d).asEquivalence, exists_picardComparison_monoidal hC d⟩
  · exact nonempty_pi_three_picard_mulEquiv hC
  · exact nonempty_groupCohomology_circle_iso_units G
  · exact nonempty_lift_iff_obstructionClass_eq_zero ρ
  · exact exists_addTorsor_isTwist ρ
  · intro L
    obtain ⟨hx, hext⟩ := hobs L.1
    exact ⟨hx, hext,
      fun h => FurtherTheory.CrossedTwist.exists_addTorsor_isTwist hC (hext.2 h)⟩

end TensorCat

end
